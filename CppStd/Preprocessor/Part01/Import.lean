/-
Macro definitions across translation units ([cpp.import]/4–/7): points of
definition and undefinition, imports of header units, and active macro
definitions.
-/
import CppStd.Preprocessor.Part01.Cond

namespace CppStd.Preprocessor.Part01

/-! ### Macro definitions and events -/

/-- A macro definition ([cpp.import]/4): the `#define` directive that
introduced it, identified by a number, together with the macro it defines.
Each `#define` directive results in a distinct macro definition. -/
structure MacroInstance where
  /-- Identifies the `#define` directive. -/
  id : Nat
  /-- The macro introduced. -/
  defn : MacroDef
  deriving Repr, DecidableEq, Inhabited

/-- An event of a translation unit or header unit that matters for macro
definitions ([cpp.import]/4): a `#define`, an `#undef`, or an import of a
header unit (the content of which is given as its events). An import of a
module unit is not an event: it does not make macro definitions active. -/
inductive Event where
  /-- `#define ...`: a point of definition of the macro definition `id`. -/
  | define (id : Nat) (d : MacroDef)
  /-- `#undef name`: a point of undefinition of every macro definition of that
  name whose point of definition precedes it. -/
  | undef (name : String)
  /-- `import header-name ;`: the point of macro import of a header unit. -/
  | importHeader (unit : List Event)
  deriving Repr, Inhabited

/-- The size of a list of events, for the termination of the recursive
functions below: imports of a header unit recurse into a strictly smaller
list. -/
def eventsSize : List Event → Nat
  | [] => 0
  | .define _ _ :: rest => 1 + eventsSize rest
  | .undef _ :: rest => 1 + eventsSize rest
  | .importHeader hu :: rest => 1 + eventsSize hu + eventsSize rest

/-! ### Points of definition and undefinition ([cpp.import]/4) -/

/-- The name of a macro definition gets a point of definition by import only if
it is not lexically identical to a keyword or to `module` or `import`. -/
def importableName (n : String) : Bool :=
  !(n ∈ CppStd.Lex.keywords) && n != "module" && n != "import"

/-- The name of the macro definition `id` in the events, if it is defined there. -/
def nameOfId : List Event → Nat → String
  | [], _ => ""
  | .define i d :: rest, id => if i == id then d.name else nameOfId rest id
  | .undef _ :: rest, id => nameOfId rest id
  | .importHeader hu :: rest, id =>
    let n := nameOfId hu id
    if n != "" then n else nameOfId rest id

theorem eventsSize_drop_le : ∀ (l : List Event) (n : Nat), eventsSize (l.drop n) ≤ eventsSize l := by
  intro l
  induction l with
  | nil => intro n; simp [eventsSize]
  | cons e rest ih =>
    intro n
    cases n with
    | zero => simp
    | succ n =>
      cases e with
      | define i d =>
        simp only [List.drop_succ_cons, eventsSize]
        exact Nat.le_trans (ih n) (Nat.le_add_left _ _)
      | undef name =>
        simp only [List.drop_succ_cons, eventsSize]
        exact Nat.le_trans (ih n) (Nat.le_add_left _ _)
      | importHeader hu =>
        simp only [List.drop_succ_cons, eventsSize]
        have := ih n
        omega

mutual
  /-- [cpp.import]/4: the index of the point of definition of the macro
  definition `id` in a translation unit or header unit: the `#define` of that
  definition, or else the first import of a header unit that contains a point
  of definition for it (only for importable names). `none` if there is none. -/
  def pointOfDefinition (evs : List Event) (id : Nat) : Option Nat :=
    match evs with
    | [] => none
    | .define i _ :: rest => if i == id then some 0 else (pointOfDefinition rest id).map (· + 1)
    | .undef _ :: rest => (pointOfDefinition rest id).map (· + 1)
    | .importHeader hu :: rest =>
      if importableName (nameOfId hu id) && (pointOfDefinition hu id).isSome then some 0
      else (pointOfDefinition rest id).map (· + 1)
  termination_by eventsSize evs
  decreasing_by
    all_goals simp_wf
    all_goals (try simp only [eventsSize])
    all_goals omega

  /-- The index of the first event of `evs` that is a point of undefinition of
  the macro definition `mi` once its point of definition has been seen (or if
  `started` holds, i.e. the point of definition precedes `evs`): an `#undef`
  of its name, or an import of a header unit that contains a point of
  undefinition for it. -/
  def firstUndef (started : Bool) (evs : List Event) (mi : MacroInstance) : Option Nat :=
    match evs with
    | [] => none
    | .define i _ :: rest => (firstUndef (started || i == mi.id) rest mi).map (· + 1)
    | .undef n :: rest =>
      if started && n == mi.defn.name then some 0 else (firstUndef started rest mi).map (· + 1)
    | .importHeader hu :: rest =>
      -- an import of a header unit containing a point of definition is itself a
      -- point of definition, hence the search for an undefinition starts there
      let started' := started || (importableName (nameOfId hu mi.id) && (pointOfDefinition hu mi.id).isSome)
      if started' && (firstUndef false hu mi).isSome then some 0
      else (firstUndef started' rest mi).map (· + 1)
  termination_by eventsSize evs
  decreasing_by
    all_goals simp_wf
    all_goals (try simp only [eventsSize])
    all_goals omega


end

/-- [cpp.import]/4: the point of undefinition of the macro definition `mi` in
a translation unit: the first `#undef` of its name after its point of
definition, or the first point of macro import of a header unit containing a
point of undefinition for it, whichever occurs first. `none` if the
definition has no point of definition or is never undefined. -/
def pointOfUndefinition (evs : List Event) (mi : MacroInstance) : Option Nat :=
  firstUndef false evs mi

/-! ### Active macro definitions ([cpp.import]/5, /6) -/

/-- [cpp.import]/5: a macro definition is active at the location `loc` of a
translation unit if it has a point of definition preceding `loc` and no point
of undefinition preceding `loc`. -/
def isActiveAt (evs : List Event) (mi : MacroInstance) (loc : Nat) : Bool :=
  match pointOfDefinition evs mi.id with
  | none => false
  | some p => p < loc && !(pointOfUndefinition evs mi).any (· < loc)

/-- Every macro definition of the unit and of the header units it imports, in
order of their `#define` directives. -/
def allInstances : List Event → List MacroInstance
  | [] => []
  | .define i d :: rest => ⟨i, d⟩ :: allInstances rest
  | .undef _ :: rest => allInstances rest
  | .importHeader hu :: rest => allInstances hu ++ allInstances rest

/-- The macro definitions of the name `n` that are active at `loc`. -/
def activeDefinitions (evs : List Event) (loc : Nat) (n : String) : List MacroInstance :=
  (allInstances evs).filter (fun mi => mi.defn.name == n && isActiveAt evs mi loc)

/-- [cpp.import]/6: if a macro would be replaced or redefined at `loc`, the
active macro definitions of its name shall all be valid redefinitions of one
another; a redefinition is checked against each of them. -/
def activeDefinitionsAgree (evs : List Event) (loc : Nat) (n : String) : Bool :=
  (activeDefinitions evs loc n).all (fun a =>
    (activeDefinitions evs loc n).all (fun b => validRedefinition a.defn b.defn))

/-- [cpp.import]/6: whether the macro `d` may replace or redefine the name `d.name`
at `loc`: every active macro definition of that name is a valid redefinition of `d`. -/
def redefinitionOK (evs : List Event) (loc : Nat) (d : MacroDef) : Bool :=
  (activeDefinitions evs loc d.name).all (fun a => validRedefinition a.defn d)

/-! ### Distinct macro definitions ([cpp.import]/4) -/

/-- The identifiers of the `#define` events of a unit. -/
def defineIds : List Event → List Nat
  | [] => []
  | .define i _ :: rest => i :: defineIds rest
  | .undef _ :: rest => defineIds rest
  | .importHeader _ :: rest => defineIds rest

/-- Number the `#define` directives of a unit from `n`: each `#define` directive
encountered when preprocessing a translation unit results in a distinct macro
definition ([cpp.import]/4). -/
def numberDefines (n : Nat) : List Event → List Event
  | [] => []
  | .define _ d :: rest => .define n d :: numberDefines (n + 1) rest
  | .undef name :: rest => .undef name :: numberDefines n rest
  | .importHeader hu :: rest => .importHeader hu :: numberDefines n rest

theorem defineIds_numberDefines_ge : ∀ (evs : List Event) (n : Nat) (id : Nat),
    id ∈ defineIds (numberDefines n evs) → n ≤ id := by
  intro evs
  induction evs with
  | nil => intro n id h; simp [numberDefines, defineIds] at h
  | cons e rest ih =>
    intro n id h
    cases e with
    | define i d =>
      simp only [numberDefines, defineIds, List.mem_cons] at h
      rcases h with h | h
      · rw [← h]; exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_succ n) (ih (n + 1) id h)
    | undef name =>
      simpa [numberDefines, defineIds] using ih n id h
    | importHeader hu =>
      simpa [numberDefines, defineIds] using ih n id h

/-- [cpp.import]/4: the `#define` directives of a unit result in pairwise
distinct macro definitions. -/
theorem numberDefines_distinct : ∀ (evs : List Event) (n : Nat), (defineIds (numberDefines n evs)).Nodup := by
  intro evs
  induction evs with
  | nil => intro n; simp [numberDefines, defineIds]
  | cons e rest ih =>
    intro n
    cases e with
    | define i d =>
      rw [numberDefines, defineIds, List.nodup_cons]
      refine ⟨?_, ih (n + 1)⟩
      intro hmem
      have := defineIds_numberDefines_ge rest (n + 1) n hmem
      omega
    | undef name => simpa [numberDefines, defineIds] using ih n
    | importHeader hu => simpa [numberDefines, defineIds] using ih n

/-! ### Checks: the example of [cpp.import]/7 -/

open Tok

/-- Convenience for the checks: tokens of a spelling. -/
def iToks (s : String) : List Tok := (lexText s).getD []

/-- The macro definition of a `#define` directive of the example. -/
def idef (id : Nat) (src : String) : Event :=
  .define id (match parseDefine (iToks (String.ofList (src.toList.drop 8))) with
    | .inr d => d
    | .inl _ => ⟨"?", false, [], false, []⟩)

/-- Importable header "a.h": `#define X 123` (#1), `#define Y 45` (#2),
`#define Z a` (#3), `#undef X`. -/
def headerA : List Event :=
  [idef 1 "#define X 123", idef 2 "#define Y 45", idef 3 "#define Z a", .undef "X"]

/-- Importable header "b.h": `import "a.h"; #define X 456  // OK`
`#define Y 6  // error`. -/
def headerB : List Event :=
  [.importHeader headerA, idef 6 "#define X 456", idef 7 "#define Y 6"]

/-- Importable header "c.h": `#define Y 45` (#4), `#define Z c` (#5). -/
def headerC : List Event := [idef 4 "#define Y 45", idef 5 "#define Z c"]

/-- Importable header "d.h": `import "c.h";`. -/
def headerD : List Event := [.importHeader headerC]

/-- Importable header "e.h": `import "a.h"; import "d.h"; int a = Y; int c = Z;`. The
text lines are not events; the location of the uses of `Y` and `Z` is 2. -/
def headerE : List Event := [.importHeader headerA, .importHeader headerD]

/-- The macro of a `#define` event. -/
def Event.macroOf : Event → Option MacroDef
  | .define _ d => some d
  | _ => none

/-- The macro definition introduced by the `#define` directive of the example. -/
def inst (id : Nat) (src : String) : MacroInstance :=
  ⟨id, (idef id src).macroOf.getD ⟨"", false, [], false, []⟩⟩

-- In "a.h", the point of definition of #1 is its `#define` and its point of
-- undefinition the `#undef X`.
#eval check (pointOfDefinition headerA 1 == some 0)
#eval check (pointOfUndefinition headerA (inst 1 "#define X 123") == some 3)

-- In "b.h", the import of "a.h" is both the point of definition and the point
-- of undefinition of #1, so #1 is not active and `#define X 456` is fine,
-- while #2 is active and `#define Y 6` is an error.
#eval check (pointOfDefinition headerB 1 == some 0)
#eval check (pointOfUndefinition headerB (inst 1 "#define X 123") == some 0)
#eval check (redefinitionOK headerB 1 (inst 6 "#define X 456").defn)
#eval check (!redefinitionOK headerB 1 (inst 7 "#define Y 6").defn)

-- In "e.h", the active definitions of `Y` (#2 and #4) agree, those of `Z`
-- (#3 and #5) do not.
#eval check ((activeDefinitions headerE 2 "Y").map (·.id) == [2, 4])
#eval check ((activeDefinitions headerE 2 "Z").map (·.id) == [3, 5])
#eval check (activeDefinitionsAgree headerE 2 "Y")
#eval check (!activeDefinitionsAgree headerE 2 "Z")

-- A module unit's export does not make its macros active in the importing
-- translation unit: `import f;` leaves `Y` undefined there.
#eval check (activeDefinitions [] 0 "Y" == [])

-- [cpp.import]/4: distinct `#define` directives give distinct definitions.
#eval check ((defineIds (numberDefines 0 headerA)).Nodup)
#eval check (defineIds (numberDefines 0 headerA) == [0, 1, 2])

-- The names `module`, `import` and keywords are not importable.
#eval check (!importableName "module" && !importableName "import" && !importableName "int" && importableName "X")

end CppStd.Preprocessor.Part01

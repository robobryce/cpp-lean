import CppStd.Iostreams.Part01.Overview
import CppStd.Iostreams.Part01.Threadsafety

/-!
# [iostream.objects] Standard iostream objects

Draft: `source/iostreams.tex`, lines 441–678: the synopsis of `<iostream>`
([iostream.syn]), the overview [iostream.objects.overview], and the narrow and
wide stream objects.
-/

namespace CppStd.Iostreams.Part01

/-- The standard C streams provided for by the functions declared in
`<cstdio>`. -/
inductive StdStream where
  /-- `stdin` -/
  | stdin
  /-- `stdout` -/
  | stdout
  /-- `stderr` -/
  | stderr
  deriving Repr, DecidableEq, Inhabited

/-- Narrow (`char`) or wide (`wchar_t`) specialization. -/
inductive CharKind where
  | narrow
  | wide
  deriving Repr, DecidableEq, Inhabited

/-- Input or output. -/
inductive Direction where
  | input
  | output
  deriving Repr, DecidableEq, Inhabited

/-- The `charT` of a character kind. -/
def CharKind.charT : CharKind → Fundamental
  | .narrow => .char
  | .wide => .wcharT

/-- One of the eight standard iostream objects ([iostream.syn]). -/
structure StdObject where
  /-- The name (`cin`, …). -/
  name : String
  /-- Narrow or wide. -/
  kind : CharKind
  /-- Controls input or output. -/
  direction : Direction
  /-- The standard C stream whose stream buffer the object is associated with. -/
  cstream : StdStream
  /-- The class type of the object: `basic_istream<charT>` or `basic_ostream<charT>`. -/
  cls : ClassTemplate
  deriving Repr, DecidableEq

/-- [iostream.syn], [narrow.stream.objects], [wide.stream.objects]: the objects. -/
def cin : StdObject := ⟨"cin", .narrow, .input, .stdin, .basicIstream⟩
/-- `cout` -/
def cout : StdObject := ⟨"cout", .narrow, .output, .stdout, .basicOstream⟩
/-- `cerr` -/
def cerr : StdObject := ⟨"cerr", .narrow, .output, .stderr, .basicOstream⟩
/-- `clog` -/
def clog : StdObject := ⟨"clog", .narrow, .output, .stderr, .basicOstream⟩
/-- `wcin` -/
def wcin : StdObject := ⟨"wcin", .wide, .input, .stdin, .basicIstream⟩
/-- `wcout` -/
def wcout : StdObject := ⟨"wcout", .wide, .output, .stdout, .basicOstream⟩
/-- `wcerr` -/
def wcerr : StdObject := ⟨"wcerr", .wide, .output, .stderr, .basicOstream⟩
/-- `wclog` -/
def wclog : StdObject := ⟨"wclog", .wide, .output, .stderr, .basicOstream⟩

/-- The objects declared in `<iostream>`, in synopsis order. -/
def objects : List StdObject := [cin, cout, cerr, clog, wcin, wcout, wcerr, wclog]

#guard objects.length = 8
#guard (objects.map (·.name)).Nodup

/-- The header `<iostream>` includes all the headers necessary to use these
objects ([iostream.objects.overview]/2): `<ios>`, `<streambuf>`, `<istream>`,
`<ostream>` ([iostream.syn]). -/
def iostreamIncludes : List String := ["<ios>", "<streambuf>", "<istream>", "<ostream>"]

#guard iostreamIncludes.length = 4

/-- The declarations of the synopsis of `<iostream>` as rows
`extern <cls> <name>;`. -/
def iostreamSynopsis : List (String × ClassTemplate × CharKind) :=
  objects.map fun o => (o.name, o.cls, o.kind)

-- The synopsis declares `istream cin`, `ostream cout/cerr/clog`, `wistream
-- wcin`, `wostream wcout/wcerr/wclog`.
#guard iostreamSynopsis == [("cin", .basicIstream, .narrow), ("cout", .basicOstream, .narrow),
  ("cerr", .basicOstream, .narrow), ("clog", .basicOstream, .narrow),
  ("wcin", .basicIstream, .wide), ("wcout", .basicOstream, .wide),
  ("wcerr", .basicOstream, .wide), ("wclog", .basicOstream, .wide)]

/-- Every object is a `basic_istream` controlling input or a `basic_ostream`
controlling output, specialized for its character kind. -/
theorem objects_cls : ∀ o ∈ objects, (o.direction = Direction.input ∧ o.cls = .basicIstream ∨
    o.direction = Direction.output ∧ o.cls = .basicOstream) := by decide

/-- The narrow objects ([narrow.stream.objects]). -/
def narrowObjects : List StdObject := objects.filter (·.kind == .narrow)

/-- The wide objects ([wide.stream.objects]). -/
def wideObjects : List StdObject := objects.filter (·.kind == .wide)

#guard narrowObjects == [cin, cout, cerr, clog]
#guard wideObjects == [wcin, wcout, wcerr, wclog]

/-- [iostream.objects.overview]/2, [narrow.stream.objects], [wide.stream.objects]:
each object controls input from, or output to, a stream buffer associated
with a standard C stream. -/
def controls (o : StdObject) (s : StdStream) : Prop :=
  o.cstream = s ∧ (o.direction = Direction.input ∨ o.direction = Direction.output)

/-- An object controls exactly the stream it is associated with. -/
theorem controls_iff (o : StdObject) (s : StdStream) : controls o s ↔ o.cstream = s :=
  ⟨fun h => h.1, fun h => ⟨h, o.direction.casesOn (Or.inl rfl) (Or.inr rfl)⟩⟩

/-- `cin` and `wcin` control input from `stdin`; `cout` and `wcout` output to
`stdout`; `cerr`, `clog`, `wcerr` and `wclog` output to `stderr`. -/
theorem objects_controls : (controls cin .stdin ∧ controls wcin .stdin) ∧
    (controls cout .stdout ∧ controls wcout .stdout) ∧
    (controls cerr .stderr ∧ controls clog .stderr ∧ controls wcerr .stderr ∧ controls wclog .stderr) ∧
    ∀ o ∈ objects, controls o .stdin ∨ controls o .stdout ∨ controls o .stderr := by
  have h : (cin.cstream = .stdin ∧ wcin.cstream = .stdin ∧ cout.cstream = .stdout ∧
      wcout.cstream = .stdout ∧ cerr.cstream = .stderr ∧ clog.cstream = .stderr ∧
      wcerr.cstream = .stderr ∧ wclog.cstream = .stderr) ∧
      ∀ o ∈ objects, o.cstream = .stdin ∨ o.cstream = .stdout ∨ o.cstream = .stderr := by decide
  refine ⟨⟨⟨h.1.1, Or.inl rfl⟩, ⟨h.1.2.1, Or.inl rfl⟩⟩,
    ⟨⟨h.1.2.2.1, Or.inr rfl⟩, ⟨h.1.2.2.2.1, Or.inr rfl⟩⟩,
    ⟨⟨h.1.2.2.2.2.1, Or.inr rfl⟩, ⟨h.1.2.2.2.2.2.1, Or.inr rfl⟩,
      ⟨h.1.2.2.2.2.2.2.1, Or.inr rfl⟩, ⟨h.1.2.2.2.2.2.2.2, Or.inr rfl⟩⟩, ?_⟩
  intro o ho
  match h.2 o ho with
  | Or.inl hs => exact Or.inl ⟨hs, o.direction.casesOn (Or.inl rfl) (Or.inr rfl)⟩
  | Or.inr (Or.inl hs) => exact Or.inr (Or.inl ⟨hs, o.direction.casesOn (Or.inl rfl) (Or.inr rfl)⟩)
  | Or.inr (Or.inr hs) => exact Or.inr (Or.inr ⟨hs, o.direction.casesOn (Or.inl rfl) (Or.inr rfl)⟩)

/-! ## [iostream.objects.overview]/1–2: `FILE` and the associated stream buffers -/

/-- `FILE` refers to the type `FILE` declared in `<cstdio>` ([c.files]). -/
def cstdioFile : EntityId := ⟨0xC5D10⟩

/-- The type `FILE` as meant in this Clause. -/
def FILE : CppType := .class_ cstdioFile

/-- [iostream.objects.overview]/1: the type name `FILE` in this Clause is the
one declared in `<cstdio>`. -/
theorem FILE_is_cstdio : FILE = CppType.class_ ⟨0xC5D10⟩ := rfl

/-- The dynamic type of the stream buffer initially associated with a
standard iostream object ([iostream.objects.overview]/2): unspecified; `none`
stands for an implementation type other than a `basic_filebuf` specialization. -/
structure StreamBufferDynTypes where
  /-- The dynamic type of the stream buffer initially associated with each object. -/
  dynType : StdObject → Option ClassTemplate
  /-- Whatever the dynamic type, the buffer has the behavior specified for
  `std::basic_filebuf<char>` (narrow objects) or `std::basic_filebuf<wchar_t>`
  (wide objects): its `charT` is that of the object. -/
  behavesLikeFilebuf : ∀ o, o ∈ objects → (dynType o = some .basicFilebuf ∨ dynType o = none) ∧
    (dynType o = some .basicFilebuf → CharKind.charT o.kind = .wcharT ∨ o.kind = .narrow) ∧
    (o.kind = .narrow ∨ dynType o = none)

/-- The dynamic type is unspecified: the implementation chooses it, subject to
the behavior requirement. -/
def dynTypeBehaviorClass : BehaviorClass := BehaviorClass.unspecified

/-- Every object is associated with a standard C stream, and every standard C
stream has an associated object. -/
theorem objects_cstream_surjective : ∀ s ∈ [StdStream.stdin, .stdout, .stderr],
    ∃ o, o ∈ objects ∧ o.cstream = s := by
  intro s _
  cases s with
  | stdin => exact ⟨cin, by decide, rfl⟩
  | stdout => exact ⟨cout, by decide, rfl⟩
  | stderr => exact ⟨cerr, by decide, rfl⟩

/-! ## The state after initialization ([narrow.stream.objects], [wide.stream.objects]) -/

/-- Formatting flags of an iostream object, as far as this Clause needs them. -/
inductive FmtFlag where
  /-- `skipws` -/
  | skipws
  /-- `unitbuf` -/
  | unitbuf
  /-- `dec` -/
  | dec
  deriving Repr, DecidableEq, Inhabited

/-- `flags() & unitbuf` is nonzero iff `unitbuf` is set. -/
def hasUnitbuf (flags : List FmtFlag) : Bool := flags.contains .unitbuf

/-- The state of a standard iostream object after initialization, as far as
this Clause specifies it. `rest` is the part of the state not mentioned here
(fill, precision, locale, …), an arbitrary type. -/
structure IosState (R : Type) where
  /-- `tie()` -/
  tie : Option StdObject
  /-- The set flags. -/
  flags : List FmtFlag
  /-- The rest of the state. -/
  rest : R

/-- The state required for `basic_ios<charT>::init(sb)` ([basic.ios.cons]),
which this Clause refers to for the "otherwise" part of the state. -/
structure InitSpec (R : Type) where
  /-- The state established by `init`. -/
  state : IosState R
  /-- `init` sets `tie()` to null. -/
  tie_none : state.tie = none
  /-- `init` sets `flags()` to `skipws | dec`, which does not include `unitbuf`. -/
  flags_skipws_dec : state.flags = [.skipws, .dec]

/-- The specified `tie()` after initialization ([narrow.stream.objects]/2,/5,
[wide.stream.objects]/2,/5). -/
def tieSpec (o : StdObject) : Option StdObject :=
  match o.name with
  | "cin" => some cout
  | "cerr" => some cout
  | "wcin" => some wcout
  | "wcerr" => some wcout
  | _ => none

/-- Whether `flags() & unitbuf` is specified to be nonzero after
initialization. -/
def unitbufSpec (o : StdObject) : Bool := o.name == "cerr" || o.name == "wcerr"

/-- Whether the subclause specifies the post-initialization state of the object
("Its state is otherwise the same as required for `basic_ios<charT>::init`"). -/
def stateSpecified (o : StdObject) : Bool := !(tieSpec o).isNone

/-- The specified post-initialization state of an object with a specified
state: `tie()` as specified, `unitbuf` as specified, everything else as
established by `basic_ios::init`. -/
def afterInit {R : Type} (init : InitSpec R) (o : StdObject) : IosState R where
  tie := (tieSpec o) <|> init.state.tie
  flags := if unitbufSpec o then .unitbuf :: init.state.flags else init.state.flags
  rest := init.state.rest

/-- A state of an object with a specified state conforms to the subclause if
it equals the specified post-initialization state. -/
def ConformsAfterInit {R : Type} (init : InitSpec R) (o : StdObject) (s : IosState R) : Prop :=
  stateSpecified o = true → s = afterInit init o

/-- [narrow.stream.objects]/2: after `cin` is initialized, `cin.tie()` returns
`&cout`, and its state is otherwise the state required by `init`. -/
theorem cin_afterInit {R : Type} (init : InitSpec R) :
    (afterInit init cin).tie = some cout ∧ (afterInit init cin).flags = [.skipws, .dec] ∧
      (afterInit init cin).rest = init.state.rest := by
  simp [afterInit, tieSpec, unitbufSpec, cin, cout, init.flags_skipws_dec]

/-- [narrow.stream.objects]/5: after `cerr` is initialized, `cerr.flags() &
unitbuf` is nonzero, `cerr.tie()` returns `&cout`, and its state is otherwise
the state required by `init`. -/
theorem cerr_afterInit {R : Type} (init : InitSpec R) :
    hasUnitbuf (afterInit init cerr).flags = true ∧ (afterInit init cerr).tie = some cout ∧
      (afterInit init cerr).rest = init.state.rest := by
  simp [afterInit, tieSpec, unitbufSpec, hasUnitbuf, cerr, cout]

/-- [wide.stream.objects]/2: after `wcin` is initialized, `wcin.tie()` returns
`&wcout`, and its state is otherwise the state required by
`basic_ios<wchar_t>::init`. -/
theorem wcin_afterInit {R : Type} (init : InitSpec R) :
    (afterInit init wcin).tie = some wcout ∧ hasUnitbuf (afterInit init wcin).flags = false ∧
      (afterInit init wcin).rest = init.state.rest := by
  simp [afterInit, tieSpec, unitbufSpec, hasUnitbuf, wcin, wcout, init.flags_skipws_dec]

/-- [wide.stream.objects]/5: after `wcerr` is initialized, `wcerr.flags() &
unitbuf` is nonzero, `wcerr.tie()` returns `&wcout`, and its state is otherwise
the state required by `basic_ios<wchar_t>::init`. -/
theorem wcerr_afterInit {R : Type} (init : InitSpec R) :
    hasUnitbuf (afterInit init wcerr).flags = true ∧ (afterInit init wcerr).tie = some wcout ∧
      (afterInit init wcerr).rest = init.state.rest := by
  simp [afterInit, tieSpec, unitbufSpec, hasUnitbuf, wcerr, wcout]

-- Exactly the four objects with a specified state are `cin`, `cerr`, `wcin`
-- and `wcerr`; `cout`, `clog`, `wcout` and `wclog` only control output.
#guard (objects.filter (stateSpecified ·)) == [cin, cerr, wcin, wcerr]

-- `unitbuf` is specified set for exactly `cerr` and `wcerr`.
#guard (objects.filter (unitbufSpec ·)) == [cerr, wcerr]

/-- `b` is the wide counterpart of the narrow object `o`: name prefixed with
`w`, same direction, same standard C stream, specialized on `wchar_t`. -/
def isWideCounterpart (o b : StdObject) : Bool :=
  b.name == "w" ++ o.name && b.direction == o.direction && b.cstream == o.cstream && b.kind == .wide

/-- The wide counterpart of a narrow object, if declared. -/
def wideCounterpart (o : StdObject) : Option StdObject := objects.find? (isWideCounterpart o)

theorem wideCounterpart_spec {o b : StdObject} (h : wideCounterpart o = some b) :
    b.name = "w" ++ o.name ∧ b.direction = o.direction ∧ b.cstream = o.cstream ∧ b.kind = .wide := by
  have := List.find?_some h
  simp only [isWideCounterpart, Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

-- The counterparts of the narrow objects.
#guard wideCounterpart cin == some wcin
#guard wideCounterpart cout == some wcout
#guard wideCounterpart cerr == some wcerr
#guard wideCounterpart clog == some wclog

/-- Each narrow object has a wide counterpart. -/
theorem wideCounterpart_exists : ∀ o ∈ narrowObjects, ∃ b, wideCounterpart o = some b := by
  intro o ho
  have h : narrowObjects = [cin, cout, cerr, clog] := by decide
  rw [h] at ho
  cases ho with
  | head _ => exact ⟨wcin, by decide⟩
  | tail _ h1 => cases h1 with
    | head _ => exact ⟨wcout, by decide⟩
    | tail _ h2 => cases h2 with
      | head _ => exact ⟨wcerr, by decide⟩
      | tail _ h3 => cases h3 with
        | head _ => exact ⟨wclog, by decide⟩
        | tail _ h4 => exact absurd h4 (by cases h4)

/-- Every wide object is the counterpart of a narrow one. -/
theorem wideCounterpart_surjective : ∀ b ∈ wideObjects, ∃ o, o ∈ narrowObjects ∧
    wideCounterpart o = some b := by
  intro b hb
  have h : wideObjects = [wcin, wcout, wcerr, wclog] := by decide
  rw [h] at hb
  cases hb with
  | head _ => exact ⟨cin, by decide, by decide⟩
  | tail _ h1 => cases h1 with
    | head _ => exact ⟨cout, by decide, by decide⟩
    | tail _ h2 => cases h2 with
      | head _ => exact ⟨cerr, by decide, by decide⟩
      | tail _ h3 => cases h3 with
        | head _ => exact ⟨clog, by decide, by decide⟩
        | tail _ h4 => exact absurd h4 (by cases h4)

/-- The pairing of the specified `tie()` targets: the wide counterpart of a
narrow object with a specified target is tied to the wide counterpart of that
target (`cin`–`cout` with `wcin`–`wcout`; `cerr`–`cout` with `wcerr`–`wcout`),
and an object without a specified `tie()` has a counterpart without one. -/
theorem tiePairing : ∀ o ∈ narrowObjects, (∀ a, tieSpec o = some a →
    ∀ b a', wideCounterpart o = some b → tieSpec b = some a' → wideCounterpart a = some a') ∧
    ∀ b, wideCounterpart o = some b → tieSpec o = none → tieSpec b = none := by
  intro o ho
  have h : narrowObjects = [cin, cout, cerr, clog] := by decide
  rw [h] at ho
  cases ho with
  | head _ =>
    exact ⟨fun a ha b a' hw h' => by
      have hb : b = wcin := Option.some.inj (hw.symm.trans (by decide : wideCounterpart cin = some wcin))
      subst hb
      rw [Option.some.inj (ha.symm.trans (by decide : tieSpec cin = some cout)),
        Option.some.inj (h'.symm.trans (by decide : tieSpec wcin = some wcout))]
      decide,
      fun b _ h => absurd h (by decide)⟩
  | tail _ h1 => cases h1 with
    | head _ =>
      exact ⟨fun a ha _ _ _ _ => by
          rw [show tieSpec cout = none from by decide] at ha; simp at ha,
        fun b hw _ => by
          have hb : b = wcout := Option.some.inj (hw.symm.trans (by decide : wideCounterpart cout = some wcout))
          subst hb; decide⟩
    | tail _ h2 => cases h2 with
      | head _ =>
        exact ⟨fun a ha b a' hw h' => by
          have hb : b = wcerr := Option.some.inj (hw.symm.trans (by decide : wideCounterpart cerr = some wcerr))
          subst hb
          rw [Option.some.inj (ha.symm.trans (by decide : tieSpec cerr = some cout)),
            Option.some.inj (h'.symm.trans (by decide : tieSpec wcerr = some wcout))]
          decide,
          fun b _ h => absurd h (by decide)⟩
      | tail _ h3 => cases h3 with
        | head _ =>
          exact ⟨fun a ha _ _ _ _ => by
              rw [show tieSpec clog = none from by decide] at ha; simp at ha,
            fun b hw _ => by
              have hb : b = wclog := Option.some.inj (hw.symm.trans (by decide : wideCounterpart clog = some wclog))
              subst hb; decide⟩
        | tail _ h4 => exact absurd h4 (by cases h4)

/-! ## [iostream.objects.overview]/3–4: construction time and lifetime -/

/-- Construction and destruction times of the standard objects and of the
first `ios_base::Init` object, in an abstract integer time. -/
structure ObjectLifetime where
  /-- Time at which the object's constructor completed. -/
  constructed : StdObject → Nat
  /-- Time of the first construction of an `ios_base::Init` object, if any. -/
  firstInit : Option Nat
  /-- Time at which the body of `main` begins execution ([basic.start.main]). -/
  mainStart : Nat
  /-- Time at which the object is destroyed, if ever. -/
  destroyed : StdObject → Option Nat
  /-- [iostream.objects.overview]/3: constructed prior to or during the first
  construction of an `ios_base::Init` object. -/
  before_firstInit : ∀ o t, firstInit = some t → constructed o ≤ t
  /-- [iostream.objects.overview]/3: … and in any case before the body of
  `main` begins execution. -/
  before_main : ∀ o, constructed o < mainStart
  /-- [iostream.objects.overview]/3: the objects are not destroyed during
  program execution. -/
  not_destroyed : ∀ o, destroyed o = none

/-- [iostream.objects.overview]/3 (footnote): a constructor of an object of
static storage duration that runs at or after the first `ios_base::Init`
construction can access the standard objects. -/
theorem ObjectLifetime.access_after_init (L : ObjectLifetime) {t t' : Nat}
    (h : L.firstInit = some t') (ht : t' ≤ t) : ∀ o, L.constructed o ≤ t :=
  fun o => Nat.le_trans (L.before_firstInit o t' h) ht

/-- In particular every object exists when the body of `main` begins. -/
theorem ObjectLifetime.exists_at_main (L : ObjectLifetime) (o : StdObject) :
    L.constructed o < L.mainStart := L.before_main o

/-- The latest time at which an object is permitted to be constructed under
/3: the first `Init` construction if there is one, otherwise just before
`main`. -/
def ObjectLifetime.latestPermitted (L : ObjectLifetime) : Nat :=
  match L.firstInit with
  | some t => t
  | none => L.mainStart - 1

theorem ObjectLifetime.constructed_le_latest (L : ObjectLifetime) (o : StdObject) :
    L.constructed o ≤ L.latestPermitted := by
  unfold ObjectLifetime.latestPermitted
  split
  · next t ht => exact L.before_firstInit o t ht
  · have := L.before_main o
    omega

/-- [iostream.objects.overview]/4 (recommended practice): if possible,
initialize the objects earlier than required: strictly before the latest
permitted time (or at the very start). -/
def InitRecommendation (L : ObjectLifetime) : Prop :=
  ∀ o, L.constructed o = 0 ∨ L.constructed o + 1 ≤ L.latestPermitted

/-- A lifetime in which everything is constructed at time 0 satisfies the
recommendation. -/
theorem InitRecommendation.of_zero {L : ObjectLifetime} (h : ∀ o, L.constructed o = 0) :
    InitRecommendation L := fun o => Or.inl (h o)

/-! ## [iostream.objects.overview]/5: the `ios_base::Init` effect of `<iostream>` -/

/-- The effect of including a header, as far as this paragraph is concerned. -/
structure HeaderEffect where
  /-- Including the header is as if it defined a variable of class
  `ios_base::Init`. -/
  definesInitObject : Bool
  /-- The storage duration of that variable. -/
  storageDuration : StorageDuration

/-- [iostream.objects.overview]/5: including `<iostream>` is as if it defined
an instance of `ios_base::Init` with static storage duration. -/
def iostreamEffect : HeaderEffect := ⟨true, .static⟩

/-- A declaration in a module interface unit. -/
inductive ModuleDecl where
  /-- A variable of class `ios_base::Init`, exported or not. -/
  | initVar (exported : Bool)
  /-- Any other declaration. -/
  | other (id : Nat)
  deriving Repr, DecidableEq

/-- A module interface unit: its declarations, in appearance order. -/
structure InterfaceUnit where
  /-- The declarations. -/
  decls : List ModuleDecl

/-- Appearance order of declarations in an interface unit ([basic.start.dynamic]). -/
def InterfaceUnit.orderedBefore (_u : InterfaceUnit) (i j : Nat) : Prop := i < j

/-- [iostream.objects.overview]/5: each C++ library module ([std.modules]) in a
hosted implementation behaves as if it contained an interface unit defining an
unexported `ios_base::Init` variable with ordered initialization
([basic.start.dynamic]). -/
structure ModuleInitEffect where
  /-- The interface unit that defines the variable. -/
  unit : InterfaceUnit
  /-- Position of the unexported `ios_base::Init` variable. -/
  position : Nat
  /-- The declaration at that position is the unexported variable. -/
  defines : unit.decls[position]? = some (.initVar false)

/-- Ordered initialization: the variable is initialized before every
declaration that follows it in the unit. -/
theorem ModuleInitEffect.ordered (m : ModuleInitEffect) {j : Nat} (hj : m.position < j)
    {_d : ModuleDecl} (_hd : m.unit.decls[j]? = some _d) : m.unit.orderedBefore m.position j := hj

/-- A translation unit importing a library module: the imported declarations
appear at the import point. -/
structure ImportingTU where
  /-- Declarations before the import. -/
  pre : List ModuleDecl
  /-- The effect of the imported module. -/
  imported : ModuleInitEffect
  /-- Declarations following the point of importation. -/
  post : List ModuleDecl

/-- The as-if translation unit. -/
def ImportingTU.asIf (tu : ImportingTU) : InterfaceUnit where
  decls := tu.pre ++ tu.imported.unit.decls ++ tu.post

/-- The note: as a result, the `Init` variable's definition is
appearance-ordered before any declaration following the point of
importation. -/
theorem ImportingTU.init_before_post (tu : ImportingTU) {d : ModuleDecl}
    (hd : d ∈ tu.post) : ∃ i j : Nat, tu.asIf.decls[i]? = some (ModuleDecl.initVar false) ∧
      tu.asIf.decls[j]? = some d ∧ i < j := by
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hd
  have hlen : tu.imported.position < tu.imported.unit.decls.length :=
    (List.getElem?_eq_some_iff.mp tu.imported.defines).1
  refine ⟨(tu.pre.length + tu.imported.position : Nat),
    (tu.pre.length + tu.imported.unit.decls.length + k : Nat), ?_, ?_, ?_⟩
  · show ((tu.pre ++ tu.imported.unit.decls ++ tu.post)[tu.pre.length + tu.imported.position]?
        : Option ModuleDecl) = some (ModuleDecl.initVar false)
    rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
      List.getElem?_append_right (by omega),
      show tu.pre.length + tu.imported.position - tu.pre.length = tu.imported.position from by omega,
      tu.imported.defines]
  · show ((tu.pre ++ tu.imported.unit.decls ++ tu.post)[tu.pre.length + tu.imported.unit.decls.length + k]?
        : Option ModuleDecl) = some d
    rw [List.getElem?_append_right (by simp only [List.length_append]; omega), List.length_append]
    rw [show tu.pre.length + tu.imported.unit.decls.length + k -
      (tu.pre.length + tu.imported.unit.decls.length) = k from by omega, hk]
  · show tu.pre.length + tu.imported.position < tu.pre.length + tu.imported.unit.decls.length + k
    omega

structure Program (P : Type) where
  /-- The program. -/
  prog : P
  /-- Whether it references any standard iostream object. -/
  references : Bool

/-- The behavior class of a program in an implementation. -/
structure ImplementationBehavior (P : Type) where
  /-- Behavior of a program. -/
  behavior : Program P → BehaviorClass

/-- [iostream.objects.overview]/5 (note): whether the `Init` definition exists
is unobservable by a program that does not reference any of the standard
iostream objects. -/
structure InitUnobservable (P : Type) (B : ImplementationBehavior P) where
  /-- Adding the `Init` definition to a program. -/
  withInit : Program P → Program P
  /-- Unobservability. -/
  unobservable : ∀ p : Program P, p.references = false → B.behavior (withInit p) = B.behavior p

/-! ## [iostream.objects.overview]/6: mixing wide and narrow operations -/

/-- Semantics of mixing operations on two streams, as a behavior class. -/
structure MixingSemantics (O : Type) where
  /-- Behavior of performing an operation on the first stream and then one on
  the second. -/
  step : O → O → BehaviorClass

/-- [iostream.objects.overview]/6: mixing operations on corresponding wide- and
narrow-character streams follows the same semantics as mixing such operations
on `FILE`s, as specified in the C standard library (ISO C 7.23.2). -/
def CMixing (cpp : MixingSemantics StdObject) (c : MixingSemantics StdStream) : Prop :=
  ∀ a ∈ objects, ∀ b ∈ objects, cpp.step a b = c.step a.cstream b.cstream

/-- The C++ semantics is the C semantics on the associated `FILE`s. -/
theorem CMixing.same {cpp : MixingSemantics StdObject} {c : MixingSemantics StdStream}
    (h : CMixing cpp c) {a b : StdObject} (ha : a ∈ objects) (hb : b ∈ objects) :
    cpp.step a b = c.step a.cstream b.cstream := h a ha b hb

/-- Corresponding narrow and wide objects are associated with the same `FILE`
and so have the same mixing semantics with any third object. -/
theorem CMixing.corresponding {cpp : MixingSemantics StdObject} {c : MixingSemantics StdStream}
    (h : CMixing cpp c) {o b : StdObject} (ho : o ∈ objects) (hb : b ∈ objects)
    (hw : wideCounterpart o = some b) : ∀ x ∈ objects, cpp.step o x = cpp.step b x := by
  intro x hx
  obtain ⟨_, _, hcs, _⟩ := wideCounterpart_spec hw
  rw [h o ho x hx, h b hb x hx, hcs]

/-! ## [iostream.objects.overview]/7: thread safety -/

/-- [iostream.objects.overview]/7: concurrent access to a synchronized
([ios.members.static]) standard iostream object's formatted and unformatted
input and output functions, or to a standard C stream, by multiple threads
does not result in a data race. -/
structure StandardStreamConcurrency (m : ThreadModel) where
  /-- Which accesses are to a standard C stream (the C standard's guarantee). -/
  isCStreamAccess : Access m.Thread m.Obj → Prop
  /-- Synchronized standard iostream objects, as objects of the model. -/
  isSynchronizedStandard : m.Obj → Prop
  /-- The guarantee of the paragraph. -/
  noRace : ∀ a b : Access m.Thread m.Obj,
    ((isSynchronizedStandard a.object ∧ a.object = b.object ∧
      a.isIOFunction = true ∧ b.isIOFunction = true) ∨
      (isCStreamAccess a ∧ isCStreamAccess b)) → ¬ m.Race a b

/-- The iostream part of the guarantee as a `NoRaceGuarantee`. -/
def StandardStreamConcurrency.ioGuarantee (c : StandardStreamConcurrency m) :
    NoRaceGuarantee m where
  isProtected a b := c.isSynchronizedStandard a.object ∧ a.object = b.object ∧
    a.isIOFunction = true ∧ b.isIOFunction = true
  noRace a b h := c.noRace a b (Or.inl h)

/-- Two accesses through the I/O functions of the same synchronized standard
iostream object never race, so their behavior is defined. -/
theorem StandardStreamConcurrency.no_race_io (c : StandardStreamConcurrency m)
    {a b : Access m.Thread m.Obj} (hs : c.isSynchronizedStandard a.object)
    (ho : a.object = b.object) (ha : a.isIOFunction = true) (hb : b.isIOFunction = true) :
    ¬ m.Race a b := c.noRace a b (Or.inl ⟨hs, ho, ha, hb⟩)

/-- Two accesses to standard C streams never race. -/
theorem StandardStreamConcurrency.no_race_cstream (c : StandardStreamConcurrency m)
    {a b : Access m.Thread m.Obj} (ha : c.isCStreamAccess a) (hb : c.isCStreamAccess b) :
    ¬ m.Race a b := c.noRace a b (Or.inr ⟨ha, hb⟩)

/-- Note: unsynchronized concurrent use of these objects and streams by
multiple threads can result in interleaved characters; see `Interleave2`. The
paragraph gives no race guarantee for unsynchronized objects: only synchronized
standard objects (through their I/O functions) and standard C streams are
protected. -/
def StandardStreamConcurrency.protectedPairs (c : StandardStreamConcurrency m) :
    NoRaceGuarantee m := c.ioGuarantee

/-- The protected pairs are exactly the I/O-function accesses to a common
synchronized standard object. -/
theorem StandardStreamConcurrency.protectedPairs_iff (c : StandardStreamConcurrency m)
    (a b : Access m.Thread m.Obj) :
    (c.protectedPairs).isProtected a b ↔ c.isSynchronizedStandard a.object ∧ a.object = b.object ∧
      a.isIOFunction = true ∧ b.isIOFunction = true := Iff.rfl

end CppStd.Iostreams.Part01

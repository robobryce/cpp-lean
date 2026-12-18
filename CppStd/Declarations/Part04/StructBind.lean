import CppStd.Declarations.Part04.FunctionDef.Replace

/-!
# [dcl.struct.bind]: structured binding declarations

[declarations.tex] lines 7814–8018 (paragraphs 1–8).
-/

namespace CppStd.Declarations.Part04

/-- [dcl.struct.bind]/1: an `sb-identifier`: an identifier, optionally with
an ellipsis (then it introduces a *structured binding pack*), with an
optional attribute-specifier-seq that appertains to the associated
structured bindings. -/
structure SbIdentifier where
  name : String
  isPack : Bool
  attrs : List String := []
  deriving Repr, DecidableEq, Inhabited

/-- An `sb-identifier` without an ellipsis is itself a structured binding. -/
def SbIdentifier.isStructuredBinding (id : SbIdentifier) : Bool := !id.isPack

/-- [dcl.struct.bind]/1: a structured binding declaration
`cv auto ref-qualifier [sb-identifier-list] initializer ;`. -/
structure StructuredBindingDecl where
  /-- The cv-qualifiers of the decl-specifier-seq. -/
  cv : CV
  /-- The optional ref-qualifier. -/
  refQualifier : RefQualifier
  /-- The `constexpr`, `constinit` or storage-class-specifier parts (`S`). -/
  s : List String
  /-- The sb-identifier-list. -/
  idents : List SbIdentifier
  /-- Names referred to by the initializer. -/
  initializerRefs : List String
  /-- The value category of the initializer expression. -/
  initializerCategory : ValueCategory
  deriving Repr, DecidableEq, Inhabited

/-- [dcl.struct.bind]/1: `cv` includes `volatile` is deprecated. -/
def StructuredBindingDecl.volatileDeprecated (d : StructuredBindingDecl) : Bool :=
  d.cv.volatile

/-- [dcl.struct.bind]/1: the hidden variable `e` is defined by
`S cv A e ;` when the initializer has array type and no ref-qualifier is
present; otherwise by `decl-specifier-seq ref-qualifier e initializer ;`
where the declaration is never interpreted as a function declaration. -/
inductive HiddenVariableDef where
  /-- Array of `cv₁ A`: `S cv A e ;`, elements initialized from the
  corresponding elements of the initializer. -/
  | arrayCopy (cv : CV) (elem : QualType) (bound : Nat)
  /-- Otherwise: a non-array variable initialized from the initializer. -/
  | initialized (ty : QualType)
  deriving Inhabited

/-- The type referenced by a reference type, otherwise the type itself. -/
def referenced (q : QualType) : QualType :=
  match q.ty with
  | .reference _ r => r
  | _ => q

/-- The type of the id-expression `e` is `E`. -/
def HiddenVariableDef.E : HiddenVariableDef → QualType
  | .arrayCopy cv elem n => QualType.mk cv (CppType.array elem (some n))
  | .initialized ty => referenced ty

/-- `E` is never a reference type ([expr.prop]): for the array form this is
immediate. -/
theorem HiddenVariableDef.arrayCopy_E_notReference (cv : CV) (elem : QualType) (n : Nat) :
    ((HiddenVariableDef.arrayCopy cv elem n).E.ty.isReference) = false := rfl

/-- For the initialized form, `E` is the type referenced by the declared
type of `e` when that is a reference; since reference types never refer to
reference types ([dcl.ref]), `E` is not a reference type. -/
theorem HiddenVariableDef.initialized_E_notReference (ty : QualType)
    (h : ¬(referenced ty).ty.isReference) : ((HiddenVariableDef.initialized ty).E.ty.isReference) = false := by
  simpa [HiddenVariableDef.E] using h

theorem referenced_reference (c : CV) (r : RefKind) (q : QualType) :
    referenced (QualType.mk c (CppType.reference r q)) = q := rfl
theorem referenced_notReference {q : QualType} (h : ¬q.ty.isReference) : referenced q = q := by
  rcases q with ⟨c, t⟩
  cases t with
  | reference r r' => exact absurd rfl h
  | _ => rfl

/-- [dcl.struct.bind]/2: the number of structured bindings that need to be
introduced; the *structured binding size* of `E`. -/
def structuredBindingSize (h : HiddenVariableDef) : Nat :=
  match h with
  | .arrayCopy _ _ n => n
  | .initialized _ => 0

/-- Number of non-pack elements in the sb-identifier-list. -/
def nonPackCount (ids : List SbIdentifier) : Nat :=
  (ids.filter (fun id => !id.isPack)).length

/-- Whether the list contains a structured binding pack. -/
def hasPack (ids : List SbIdentifier) : Bool :=
  ids.any (fun id => id.isPack)

/-- [dcl.struct.bind]/2: the count rule. Without a pack the number of
elements shall equal the structured binding size; otherwise the number of
non-pack elements shall be no more than it, and the pack holds the rest. -/
def countRule (ids : List SbIdentifier) (size : Nat) : Conformance :=
  if !hasPack ids then
    if ids.length == size then .wellFormed else .illFormed
  else if nonPackCount ids ≤ size then .wellFormed else .illFormed

theorem countRule_noPack_exact (ids : List SbIdentifier) (size : Nat)
    (h : ¬hasPack ids) (hn : ids.length = size) : countRule ids size = .wellFormed := by
  simp [countRule, h, hn]

theorem countRule_noPack_wrong (ids : List SbIdentifier) (size : Nat)
    (h : ¬hasPack ids) (hn : ids.length ≠ size) : countRule ids size = .illFormed := by
  simp [countRule, h, hn]

theorem countRule_pack (ids : List SbIdentifier) (size : Nat)
    (h : hasPack ids) (hn : nonPackCount ids ≤ size) : countRule ids size = .wellFormed := by
  simp [countRule, h, hn]

/-- [dcl.struct.bind]/2: the size of the structured binding pack. -/
def packSize (ids : List SbIdentifier) (size : Nat) : Nat :=
  size - nonPackCount ids

/-- [dcl.struct.bind]/3: `SBᵢ`, the `i`th structured binding after expanding
the pack. The pack contributes `packSize` bindings `vₖ` (numbered as the
identifier's position). -/
def expandPacks : List SbIdentifier → Nat → List String
  | [], _ => []
  | id :: rest, ps =>
    (if id.isPack then (List.range ps).map (fun k => id.name ++ s!"[{k}]") else [id.name]) ++
      expandPacks rest ps

/-- [dcl.struct.bind]/3: the structured bindings `SBᵢ`, in order. -/
def structuredBindings (ids : List SbIdentifier) (size : Nat) : List String :=
  expandPacks ids (packSize ids size)

/-- Number of structured binding packs in the list. -/
def packCount (ids : List SbIdentifier) : Nat := (ids.filter (fun id => id.isPack)).length

theorem expandPacks_length (ids : List SbIdentifier) (ps : Nat) :
    (expandPacks ids ps).length = nonPackCount ids + packCount ids * ps := by
  induction ids with
  | nil => simp [expandPacks, nonPackCount, packCount]
  | cons id rest ih =>
    simp only [expandPacks, List.length_append, nonPackCount, packCount] at ih ⊢
    split
    · next h =>
      simp [h, ih, List.length_map, Nat.add_mul, Nat.one_mul]
      omega
    · next h =>
      have h' : id.isPack = false := by
        cases hb : id.isPack <;> simp_all
      simp [h', ih]
      omega

/-- With exactly one pack and no more non-pack elements than the structured
binding size, exactly `size` bindings are introduced. -/
theorem structuredBindings_length (ids : List SbIdentifier) (size : Nat)
    (h₁ : packCount ids = 1) (h₂ : nonPackCount ids ≤ size) :
    (structuredBindings ids size).length = size := by
  simp only [structuredBindings, expandPacks_length, h₁, packSize]
  omega

/-- Number of structured bindings introduced; with a pack it is exactly the
structured binding size. -/
theorem structuredBindings_length_noPack (ids : List SbIdentifier) (size : Nat)
    (h : ¬hasPack ids) : (structuredBindings ids size).length = ids.length := by
  have hf : ids.filter (fun id => id.isPack) = [] :=
    List.filter_eq_nil_iff.mpr fun id hid hp =>
      h (List.any_eq_true.mpr ⟨id, hid, hp⟩)
  have hf' : ids.filter (fun id => !id.isPack) = ids :=
    List.filter_eq_self.mpr fun id hid => by
      simp only [Bool.not_eq_true']
      exact (Bool.eq_false_iff).mpr fun hp => h (List.any_eq_true.mpr ⟨id, hid, hp⟩)
  simp [structuredBindings, expandPacks_length, nonPackCount, packCount, hf, hf']

/-- [dcl.struct.bind]/4: if the declaration appears as a condition, the
decision variable is `e`. -/
def conditionDecisionVariable : String := "e"

/-- [dcl.struct.bind]/5: if the initializer refers to a name introduced by
the declaration, the program is ill-formed. -/
def initializerRule (d : StructuredBindingDecl) : Conformance :=
  if d.initializerRefs.any (fun n => d.idents.any (fun id => id.name == n)) then
    .illFormed
  else .wellFormed

theorem initializerRule_selfReference (d : StructuredBindingDecl)
    (h : ∃ n ∈ d.initializerRefs, ∃ id ∈ d.idents, id.name == n) :
    initializerRule d = .illFormed := by
  obtain ⟨n, hn, id, hid, heq⟩ := h
  have heq' : id.name = n := by simpa using heq
  simp only [initializerRule, List.any_eq_true, beq_iff_eq]
  rw [if_pos ⟨n, hn, id, hid, heq'⟩]

theorem initializerRule_ok (d : StructuredBindingDecl)
    (h : ∀ n ∈ d.initializerRefs, ∀ id ∈ d.idents, id.name ≠ n) :
    initializerRule d = .wellFormed := by
  simp only [initializerRule, List.any_eq_true, beq_iff_eq]
  rw [if_neg]
  intro ⟨n, hn, id, hid, heq⟩
  exact h n hn id hid heq

/-- [dcl.struct.bind]/6–8: the three protocols determining the structured
binding size and the meaning of each `SBᵢ`. -/
inductive BindingProtocol where
  /-- [dcl.struct.bind]/6: `E` is an array type with element type `T`. -/
  | arrayLike (elem : QualType) (bound : Nat)
  /-- [dcl.struct.bind]/7: `std::tuple_size<E>` names a complete class type
  with a member `value`; `get<i>` is looked up as a member (`memberGet`)
  or via ADL. -/
  | tupleLike (size : Nat) (memberGet : Bool) (elemTypes : List QualType)
  /-- [dcl.struct.bind]/8: all non-static data members of `E` are direct
  members of `E` or of the same base class, `E` has no anonymous union
  member. -/
  | dataMembers (members : List (String × QualType)) (allSameClass : Bool) (noAnonUnion : Bool)
  deriving Inhabited

/-- The structured binding size under each protocol. -/
def BindingProtocol.size : BindingProtocol → Nat
  | .arrayLike _ n => n
  | .tupleLike n _ _ => n
  | .dataMembers ms _ _ => ms.length

/-- [dcl.struct.bind]/6: `E` shall not be an array of unknown bound. -/
def arrayBoundRule (bound : Option Nat) : Conformance :=
  match bound with
  | some _ => .wellFormed
  | none => .illFormed

theorem arrayBoundRule_unknown : arrayBoundRule none = .illFormed := rfl
theorem arrayBoundRule_known (n : Nat) : arrayBoundRule (some n) = .wellFormed := rfl

/-- [dcl.struct.bind]/6: each `SBᵢ` names an lvalue referring to element `i`
of the array, with type `T`; the top-level cv-qualifiers of `T` are `cv`. -/
def BindingProtocol.referencedType : BindingProtocol → Nat → Option QualType
  | .arrayLike elem _, _ => some elem
  | .tupleLike _ _ ts, i => ts[i]?
  | .dataMembers ms _ _, i => (ms[i]?.map Prod.snd)

/-- [dcl.struct.bind]/8: `SBᵢ` refers to member `mᵢ` of `e`. -/
def BindingProtocol.memberName : BindingProtocol → Nat → Option String
  | .dataMembers ms _ _, i => (ms[i]?.map Prod.fst)
  | _, _ => none

/-- [dcl.struct.bind]/7: the initializer of `rᵢ` is `e.get<i>()` if a
search for `get` in the scope of `E` finds a function template whose first
template parameter is a constant template parameter; otherwise
`get<i>(e)` with argument-dependent lookup. Ordinary unqualified lookup is
not performed. -/
def tupleInitializer (p : BindingProtocol) (i : Nat) : Option String :=
  match p with
  | .tupleLike _ memberGet _ => some (if memberGet then s!"e.get<{i}>()" else s!"get<{i}>(e)")
  | _ => none

/-- [dcl.struct.bind]/7: `e` is an lvalue if the type of `e` is an lvalue
reference, and an xvalue otherwise. -/
def eValueCategory (eIsLvalueRef : Bool) : ValueCategory :=
  if eIsLvalueRef then .lvalue else .xvalue

/-- [dcl.struct.bind]/7: the type `Uᵢ` of the variable `rᵢ`: `Tᵢ` if the
initializer is a prvalue, lvalue reference to `Tᵢ` if it is an lvalue, and
rvalue reference to `Tᵢ` otherwise. -/
def uType (t : QualType) (c : ValueCategory) : CppType :=
  match c with
  | .prvalue => t.ty
  | .lvalue => .reference .lvalue t
  | .xvalue => .reference .rvalue t

theorem uType_prvalue (t : QualType) : uType t .prvalue = t.ty := rfl
theorem uType_lvalue (t : QualType) : uType t .lvalue = CppType.reference .lvalue t := rfl
theorem uType_xvalue (t : QualType) : uType t .xvalue = CppType.reference .rvalue t := rfl

/-- The variables `rᵢ` introduced by the tuple protocol. -/
structure TupleVariables where
  /-- Types `Tᵢ` (`std::tuple_element<i, E>::type`). -/
  tTypes : List QualType
  /-- Value category of each initializer. -/
  categories : List ValueCategory
  deriving Inhabited

/-- `Uᵢ rᵢ = initializer ;` -/
def TupleVariables.uTypes (v : TupleVariables) : List CppType :=
  (v.tTypes.zip v.categories).map (fun p => uType p.1 p.2)

/-- The initialization of `e` is sequenced before that of every `rᵢ`, and
`rᵢ` is sequenced before `rⱼ` whenever `i < j`. -/
inductive Sequenced where
  | before | after | incomparable
  deriving Repr, DecidableEq, Inhabited

/-- Sequencing of the tuple-protocol initializations. -/
def tupleSequencing : String → Nat → String → Nat → Sequenced
  | "e", _, "r", _ => .before
  | "r", _, "e", _ => .after
  | "r", i, "r", j => if i < j then .before else if j < i then .after else .incomparable
  | _, _, _, _ => .incomparable

theorem tupleSequencing_e_before_r (i : Nat) : tupleSequencing "e" 0 "r" i = .before := by
  cases i <;> rfl

theorem tupleSequencing_r_order {i j : Nat} (h : i < j) :
    tupleSequencing "r" i "r" j = .before := by
  simp [tupleSequencing, h]

/-- [dcl.struct.bind]/8: the data-member protocol conformance. -/
def dataMemberRule (p : BindingProtocol) : Conformance :=
  match p with
  | .dataMembers _ ok anon => if ok && anon then .wellFormed else .illFormed
  | _ => .wellFormed

/-- [dcl.struct.bind]/8: a bit-field member gives a bit-field lvalue. -/
def isBitField (members : List (String × QualType)) (bitfields : List String) (i : Nat) : Bool :=
  match members[i]? with
  | some (n, _) => bitfields.contains n
  | none => false

/-- Overall conformance of a structured binding declaration. -/
def StructuredBindingDecl.conformance (d : StructuredBindingDecl) (size : Nat) : Conformance :=
  if initializerRule d = .illFormed then .illFormed
  else countRule d.idents size

namespace StructuredBindingExamples

/-- `struct C { int x, y, z; };` with `auto [a, b, c] = C();`. -/
def cProtocol : BindingProtocol :=
  .dataMembers [("x", QualType.unqual (CppType.fundamental .int)),
    ("y", QualType.unqual (CppType.fundamental .int)),
    ("z", QualType.unqual (CppType.fundamental .int))] true true

#guard cProtocol.size == 3
#guard countRule [{ name := "a", isPack := false }, { name := "b", isPack := false },
    { name := "c", isPack := false }] cProtocol.size == .wellFormed

-- `auto [d, ...e] = C();`: the pack `e` contains two bindings.
#guard packSize [{ name := "d", isPack := false }, { name := "e", isPack := true }] 2 == 1
#guard packSize [{ name := "d", isPack := false }, { name := "e", isPack := true }] 3 == 2

-- `auto [l, m, n, o, ...p] = C();`: structured binding size is too small.
#guard countRule [{ name := "l", isPack := false }, { name := "m", isPack := false },
    { name := "n", isPack := false }, { name := "o", isPack := false },
    { name := "p", isPack := true }] 3 == .illFormed

/-- Array protocol: `int(&)[2]` has size 2 and element type `int`. -/
def arrProtocol : BindingProtocol := .arrayLike (QualType.unqual (CppType.fundamental .int)) 2

#guard arrProtocol.size == 2
#guard arrProtocol.referencedType 1 == some (QualType.unqual (CppType.fundamental .int))
#guard arrayBoundRule none == .illFormed

/-- Tuple protocol: `std::tuple<int, double>` with ADL `get`. -/
def tupProtocol : BindingProtocol :=
  .tupleLike 2 false [QualType.unqual (CppType.fundamental .int),
    QualType.unqual (CppType.fundamental .double)]

#guard tupProtocol.size == 2
#guard tupleInitializer tupProtocol 1 == some "get<1>(e)"
#guard tupleInitializer (BindingProtocol.tupleLike 2 true [QualType.unqual (CppType.fundamental .int), QualType.unqual (CppType.fundamental .double)]) 0 == some "e.get<0>()"
#guard uType (QualType.unqual (CppType.fundamental .int)) .lvalue ==
    CppType.reference .lvalue (QualType.unqual (CppType.fundamental .int))

/-- The example of [dcl.struct.bind]/8: `const auto [x, y] = f();` with
`struct S { mutable int x1 : 2; volatile double y1; }`. -/
def sMembers : List (String × QualType) :=
  [("x1", QualType.unqual (CppType.fundamental .int)),
    ("y1", QualType.mk CV.v (CppType.fundamental .double))]

#guard isBitField sMembers ["x1"] 0
#guard !isBitField sMembers ["x1"] 1

/-- The self-reference rule. -/
def selfRef : StructuredBindingDecl :=
  { cv := CV.none, refQualifier := none, s := ["auto"], idents := [{ name := "x", isPack := false }],
    initializerRefs := ["x"], initializerCategory := .prvalue }

#guard initializerRule selfRef == .illFormed
#guard selfRef.conformance 1 == .illFormed

end StructuredBindingExamples

end CppStd.Declarations.Part04

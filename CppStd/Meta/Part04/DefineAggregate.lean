import CppStd.Meta.Part04.Common
import CppStd.Meta.Part04.AccessContext
import CppStd.Meta.Part04.AccessQueries
import CppStd.Meta.Part04.MemberQueries
import CppStd.Meta.Part04.Layout
import CppStd.Meta.Part04.Annotation
import CppStd.Meta.Part04.Extract
import CppStd.Meta.Part04.Substitute
import CppStd.Meta.Part04.Result
import CppStd.Meta.Part04.Traits

/-!
# [meta.reflection.define.aggregate] Reflection class definition generation
-/

namespace CppStd.Meta.Part04

open Info

/-- `std::meta::data_member_options`. -/
structure DataMemberOptions where
  /-- `optional<name-type> name`. -/
  name : Option String
  /-- `optional<int> alignment`. -/
  alignment : Option Int
  /-- `optional<int> bit_width`. -/
  bit_width : Option Int
  /-- `bool no_unique_address = false`. -/
  no_unique_address : Bool := false
  /-- `vector<info> annotations`. -/
  annotations : List Info := []
  deriving DecidableEq

/-- [meta.reflection.define.aggregate]/2: `data_member_options` and its
`name-type` are not structural types; their values are consteval-only. -/
def DataMemberOptions.isStructural : DataMemberOptions → Bool := fun _ => false

/-- The type `T` of a data member description produced by `data_member_spec`. -/
def dataMemberSpecType (m : Model) (type : Info) : QualType :=
  match (dealias type).construct with
  | .type q => q
  | _ => .unqual (.fundamental .void)

/-- [meta.reflection.define.aggregate]/4: the *Throws* conditions of
`data_member_spec(type, options)`. -/
def dataMemberSpecThrows (m : Model) (type : Info) (o : DataMemberOptions) : Bool :=
  let T := dataMemberSpecType m type
  let objectOrReference (q : QualType) : Bool := match q.ty with
    | .reference _ _ => true
    | t => !t.isFunction
  !(objectOrReference T) ||
    (match o.name with
    | some n => !m.isValidIdentifier n
    | none => o.bit_width.isNone || !o.annotations.isEmpty) ||
    (match o.bit_width with
    | some V =>
        !(match T.ty with
          | .fundamental f => f.isIntegral
          | .enum _ => true
          | _ => false) || o.alignment.isSome || o.no_unique_address || V < 0 ||
          (V == 0 && o.name.isSome) ||
          (o.name.isNone && (T.cv.const || T.cv.volatile))
    | none => false) ||
    (match o.alignment with
    | some A => !(m.isAlignmentValue A && m.alignof T.ty ≤ A.toNat)
    | none => false) ||
    !(o.annotations.all fun r => (typeOf r).isType && match (typeOf r).construct with
      | .type q => !q.ty.isArray
      | _ => false)

/-- [meta.reflection.define.aggregate]/3: the data member description
`(T, N, A, W, NUA, ANN)` returned by `data_member_spec`. -/
def dataMemberSpecBody (m : Model) (type : Info) (o : DataMemberOptions) : DataMemberDescription :=
  .mk (dataMemberSpecType m type) o.name o.alignment o.bit_width o.no_unique_address
    (InfoList.ofList o.annotations)

/-- `consteval info data_member_spec(info type, data_member_options options);` -/
def dataMemberSpec (m : Model) (type : Info) (o : DataMemberOptions) : MetaResult Info :=
  MetaResult.guard (dataMemberSpecThrows m type o = false) ⟨.dataMemberDescription (dataMemberSpecBody m type o)⟩

theorem dataMemberSpec_ok (m : Model) (type : Info) (o : DataMemberOptions)
    (h : dataMemberSpecThrows m type o = false) :
    dataMemberSpec m type o = .ok ⟨.dataMemberDescription (dataMemberSpecBody m type o)⟩ := by
  simp [dataMemberSpec, h, MetaResult.guard_true]

theorem dataMemberSpec_throws (m : Model) (type : Info) (o : DataMemberOptions)
    (h : dataMemberSpecThrows m type o = true) :
    dataMemberSpec m type o = .throwsMetaException := by
  simp [dataMemberSpec, h, MetaResult.guard_false]

/-- `consteval bool is_data_member_spec(info r);` -/
def isDataMemberSpec (r : Info) : Bool :=
  match r.construct with
  | .dataMemberDescription _ => true
  | _ => false

/-- Whether two data member descriptions may be members of the same class: if
both are named, their names differ or either is `_` ([class.mem]/4). -/
def distinctMemberNames (rK rL : Info) : Bool :=
  match rK.construct, rL.construct with
  | .dataMemberDescription (.mk _ NK _ _ _ _), .dataMemberDescription (.mk _ NL _ _ _ _) =>
      match NK, NL with
      | some NK, some NL => !(NK == NL) || NK == "_" || NL == "_"
      | _, _ => true
  | _, _ => true

/-- [meta.reflection.define.aggregate]/8: the conditions under which
`define_aggregate(class_type, mdescrs)` is a constant expression: `C` is
cv-unqualified, not complete at any point of the evaluation, every element of
`mdescrs` is a data member description whose type is complete, and the members
have distinct names. -/
def defineAggregateConstantWhen (m : Model) (ec : EvalContext) (class_type : Info) (mdescrs : List Info) :
    Bool :=
  let C := dealias class_type
  match C.construct with
  | .type Q =>
      match Q with
      | .mk cv (.class_ c) =>
          !cv.const && !cv.volatile && ec.all (fun P => !m.completeAt c P) &&
            mdescrs.all isDataMemberSpec &&
            mdescrs.all (fun r => memberTypeComplete m ec r) &&
            (mdescrs.zipIdx).all fun (rK, k) => (mdescrs.drop (k + 1)).all (distinctMemberNames rK)
      | _ => false
  | _ => false
where
  /-- Whether `r` is a data member description whose type `T` is complete. -/
  memberTypeComplete (m : Model) (ec : EvalContext) (r : Info) : Bool :=
    match r.construct with
    | .dataMemberDescription (.mk T _ _ _ _ _) => m.isCompleteType ec ⟨.type T⟩
    | _ => false

/-- The injected declaration produced by `define_aggregate`
([meta.reflection.define.aggregate]/9): for each data member description
`(T, N, A, W, NUA, ANN)`, an unnamed bit-field when `N` is `⊥`, otherwise a
non-static data member named `N`, in order, all public. -/
def DefineAggregate.memberOf (c : EntityId) : Info → Construct
  | ⟨.dataMemberDescription (.mk T N A W nua ann)⟩ =>
      match N with
      | none => .unnamedBitField c (.mk T none A W nua ann)
      | some n => .nonstaticDataMember n c (.mk T (some n) A W nua ann)
  | _ => .null

/- [meta.reflection.define.aggregate]/10: the members of the class scope of
the injected declaration `D`, in declaration order. -/
def defineAggregateMembers (class_type : Info) (mdescrs : List Info) : List Construct :=
  match (dealias class_type).construct with
  | .type (.mk _ (.class_ c)) => mdescrs.map (DefineAggregate.memberOf c)
  | _ => []

/- `consteval info define_aggregate(info class_type, R&& mdescrs);`: returns
`class_type` when the call is a constant expression. -/
def defineAggregate (m : Model) (ec : EvalContext) (class_type : Info) (mdescrs : List Info) :
    MetaResult Info :=
  MetaResult.guard (defineAggregateConstantWhen m ec class_type mdescrs) class_type

theorem defineAggregate_ok (m : Model) (ec : EvalContext) (class_type : Info) (mdescrs : List Info)
    (h : defineAggregateConstantWhen m ec class_type mdescrs = true) :
    defineAggregate m ec class_type mdescrs = .ok class_type := by
  simp [defineAggregate, h, MetaResult.guard_true]

/- Every member of the injected declaration is an unnamed bit-field or a
non-static data member of `C`. -/
theorem defineAggregateMembers_mem (cv : CV) (c : EntityId) (mdescrs : List Info)
    (hspec : mdescrs.all isDataMemberSpec = true) (x : Construct)
    (h : x ∈ defineAggregateMembers ⟨.type (.mk cv (.class_ c))⟩ mdescrs) :
    (∃ d, x = .unnamedBitField c d) ∨ (∃ n d, x = .nonstaticDataMember n c d) := by
  have hd : (dealias ⟨.type (.mk cv (.class_ c))⟩ : Info) = ⟨.type (.mk cv (.class_ c))⟩ := by
    rw [Info.dealias]
    (rintro _ _ h; cases h) <;> rfl
  rw [defineAggregateMembers, hd] at h
  rcases List.mem_map.mp h with ⟨r, hr, rfl⟩
  have := List.all_eq_true.mp hspec r hr
  simp only [isDataMemberSpec] at this
  cases r with
  | mk c' =>
      cases c' with
      | dataMemberDescription d =>
          cases d with
          | mk T N A W nua ann =>
              cases N with
              | none => exact Or.inl ⟨_, rfl⟩
              | some n => exact Or.inr ⟨n, _, rfl⟩
      | _ => cases this

/-! ## The example of [meta.reflection.define.aggregate]/1 -/

namespace DefineAggregateExample

/- An empty-class aggregate with a single `int` member. -/
def model : Model :=
  { (default : Model) with
    isValidIdentifier := fun s => s.all (fun c => c.isAlpha || c == '_')
    templateIdValid := fun _ _ => true }

/- `data_member_spec(^^int, {.name = "x"})` describes `(int, x, ⊥, ⊥, false, {})`. -/
#guard dataMemberSpec model ⟨.type (.unqual (.fundamental .int))⟩ { name := some "x", alignment := none, bit_width := none }
  == .ok ⟨.dataMemberDescription
    (.mk (.unqual (.fundamental .int)) (some "x") none none false .nil)⟩

/- `is_data_member_spec` is `true` for the result. -/
#guard (dataMemberSpec model ⟨.type (.unqual (.fundamental .int))⟩ { name := some "x", alignment := none, bit_width := none }).map isDataMemberSpec
  == .ok true

/- `data_member_spec` throws for an unnamed member without a bit-width. -/
#guard dataMemberSpec model ⟨.type (.unqual (.fundamental .int))⟩
    { name := none, alignment := none, bit_width := none } == .throwsMetaException

/- The members generated for `C` from two descriptions, in order. -/
#guard defineAggregateMembers ⟨.type (.unqual (.class_ ⟨9⟩))⟩
    [⟨.dataMemberDescription (.mk (.unqual (.fundamental .int)) (some "a") none none false .nil)⟩,
     ⟨.dataMemberDescription (.mk (.unqual (.fundamental .int)) none none (some 3) false .nil)⟩]
  == [.nonstaticDataMember "a" ⟨9⟩ (.mk (.unqual (.fundamental .int)) (some "a") none none false .nil),
      .unnamedBitField ⟨9⟩ (.mk (.unqual (.fundamental .int)) none none (some 3) false .nil)]

end DefineAggregateExample

end CppStd.Meta.Part04

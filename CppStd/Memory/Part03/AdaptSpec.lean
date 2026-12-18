import CppStd.Memory.Part03.Adapt

/-!
# Requirements, destructor forms and conversion functions of `out_ptr_t` / `inout_ptr_t`
([out.ptr.t]/3–17, [inout.ptr.t]/3–19, [out.ptr], [inout.ptr]).

The paragraphs that the `Smart`/`Storage` model of `Adapt.lean` does not spell out are
made explicit here: the `NullablePointer` requirement on `Pointer`, the exemption of
program-defined specializations, the data-race remark on the conversion functions, the
`POINTER_OF_OR` / `SP` conversions and the `reset` / `Smart(...)` destructor forms, the
release-statement of `inout_ptr_t`, and the pointer values returned by the conversion
functions.
-/

namespace CppStd.Memory.Part03

namespace Adapt

open World SharedPtr

/-! ## `Pointer` meets the NullablePointer requirements ([out.ptr.t]/3, [inout.ptr.t]/3) -/

/-- The NullablePointer requirements ([nullablepointer.requirements]) for the `Pointer`
template argument: a null pointer value, `p == nullptr` / `p != nullptr` and `p == q`,
with `p == nullptr` exactly for null pointer values and equality reflexive. -/
structure NullablePointer (P : Type) where
  /-- `nullptr` converted to `P`. -/
  null : P
  /-- Whether `p` is a null pointer value. -/
  isNull : P → Bool
  /-- `p == q`. -/
  beq : P → P → Bool
  /-- `p == nullptr` iff `p` is a null pointer value. -/
  beq_null : ∀ p, beq p null = isNull p
  /-- `p == p`. -/
  beq_refl : ∀ p, beq p p = true

/-- `p != q` is `!(p == q)` ([nullablepointer.requirements]). -/
def NullablePointer.bne (N : NullablePointer P) (p q : P) : Bool := !N.beq p q

theorem NullablePointer.bne_null (N : NullablePointer P) (p : P) : N.bne p N.null = !N.isNull p := by
  show (!(N.beq p N.null)) = _
  rw [N.beq_null]

/-- `Addr` as the `Pointer` type of the model: addresses with `0` as the null pointer. -/
def NullablePointer.addr : NullablePointer Addr :=
  { null := 0, isNull := fun p => p == 0, beq := fun p q => p == q, beq_null := fun _ => rfl, beq_refl := fun _ => by simp }

theorem NullablePointer.addr_null (p : Addr) : NullablePointer.addr.isNull p = true ↔ p = 0 := by
  simp [NullablePointer.addr]

/-! ## Program-defined specializations ([out.ptr.t]/4, [inout.ptr.t]/4) -/

/-- A template argument of `out_ptr_t<Smart, Pointer, Args...>` / `inout_ptr_t<Smart, Pointer, Args...>`
together with whether the type is program-defined. -/
structure TemplateArg where
  /-- The type is program-defined (not supplied by the implementation). -/
  programDefined : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- An instantiation of the class template: the primary template, or a program-defined
specialization together with the template arguments it is instantiated with. -/
inductive Specialization where
  /-- The primary template. -/
  | primary
  /-- A program-defined specialization `out_ptr_t<Args...>` / `inout_ptr_t<Args...>`. -/
  | programDefined (args : List TemplateArg)
  deriving Repr, DecidableEq

/-- [out.ptr.t]/4, [inout.ptr.t]/4: the specialization "depends on at least one
program-defined type". -/
def Specialization.dependsOnProgramType : Specialization → Bool
  | .primary => false
  | .programDefined args => args.any (·.programDefined)

/-- Whether the requirements for the primary template apply to the instantiation. -/
def Specialization.requirementsApply (sp : Specialization) : Prop := sp.dependsOnProgramType = false

/-- How an instantiation of the adaptor behaves relative to the requirements for the
primary template. -/
structure PrimaryTemplateBehaviour where
  /-- The constructor binds `smart`, forwards `args`, value-initializes `p` and
  resets / empties `s` ([out.ptr.t]/6, [inout.ptr.t]/6). -/
  ctorOk : Bool
  /-- The destructor resets `s` with `static_cast<SP>(p)` and the arguments when `p`
  is non-null ([out.ptr.t]/9, [inout.ptr.t]/11). -/
  dtorOk : Bool
  /-- The conversion functions return views of `p` and have the stated preconditions
  ([out.ptr.t]/10–17, [inout.ptr.t]/12–19). -/
  convOk : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Whether all requirements of the primary template are met. -/
def PrimaryTemplateBehaviour.meets (b : PrimaryTemplateBehaviour) : Bool :=
  b.ctorOk && b.dtorOk && b.convOk

/-- [out.ptr.t]/4, [inout.ptr.t]/4: a specialization shall meet the requirements for the
primary template; a program-defined specialization that depends on at least one
program-defined type need not. (The requirements are semantic, so a violation by
another specialization is ill-formed, no diagnostic required.) -/
def specializationConformance (sp : Specialization) (b : PrimaryTemplateBehaviour) : CppStd.Conformance :=
  if sp.dependsOnProgramType then .wellFormed
  else if b.meets then .wellFormed else .illFormedNDR

/-- The exemption: a program-defined specialization depending on a program-defined type
may behave arbitrarily. -/
theorem specializationConformance_exempt (sp : Specialization) (b : PrimaryTemplateBehaviour)
    (h : sp.dependsOnProgramType = true) : specializationConformance sp b = .wellFormed := by
  simp [specializationConformance, h]

theorem specializationConformance_primary (b : PrimaryTemplateBehaviour) :
    specializationConformance .primary b = if b.meets then .wellFormed else .illFormedNDR := by
  simp [specializationConformance, Specialization.dependsOnProgramType]

/-- The primary template itself shall meet its own requirements: failing any of them is
a violation. -/
theorem specializationConformance_primary_violation (b : PrimaryTemplateBehaviour)
    (h : b.meets = false) : specializationConformance .primary b = .illFormedNDR := by
  rw [specializationConformance_primary, h]
  rfl

theorem specializationConformance_primary_ok (b : PrimaryTemplateBehaviour) (h : b.meets = true) :
    specializationConformance .primary b = .wellFormed := by
  rw [specializationConformance_primary, h]
  rfl

/-- A program-defined specialization none of whose template arguments is a
program-defined type gets no exemption. -/
theorem specializationConformance_programDefined_noProgramType (args : List TemplateArg)
    (h : args.all (·.programDefined = false)) (b : PrimaryTemplateBehaviour) :
    specializationConformance (Specialization.programDefined args) b = if b.meets then .wellFormed else .illFormedNDR := by
  have hd : (Specialization.programDefined args).dependsOnProgramType = false := by
    simp only [Specialization.dependsOnProgramType]
    cases hany : args.any (·.programDefined) with
    | true =>
        obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp hany
        have hfa : a.programDefined = false := of_decide_eq_true (List.all_eq_true.mp h a ha)
        rw [hfa] at hp
        exact absurd hp (by simp)
    | false => rfl
  simp [specializationConformance, hd]

theorem specializationConformance_programDefined_withProgramType {args : List TemplateArg} {a : TemplateArg}
    (ha : a ∈ args) (h : a.programDefined = true) (b : PrimaryTemplateBehaviour) :
    specializationConformance (.programDefined args) b = .wellFormed := by
  refine specializationConformance_exempt _ b ?_
  simp only [Specialization.dependsOnProgramType, List.any_eq_true]
  exact ⟨a, ha, h⟩

/-! ## Concurrent evaluations of the conversion functions ([out.ptr.t]/5, [inout.ptr.t]/5) -/

/-- The members of the adaptor object. -/
inductive Member where
  /-- `Smart& s`. -/
  | s
  /-- `tuple<Args...> a`. -/
  | a
  /-- `Pointer p`. -/
  | p
  deriving Repr, DecidableEq

/-- The conversion functions of the adaptors: `constexpr operator Pointer*() const noexcept`
and `operator void**() const noexcept`. -/
inductive Conversion where
  /-- `operator Pointer*()`. -/
  | pointerStar
  /-- `operator void**()`. -/
  | voidPtrStar
  deriving Repr, DecidableEq, Inhabited

/-- The exposition-only member that every evaluation of a conversion function accesses:
the returned pointer is `addressof(p)` or aliases `p` ([out.ptr.t]/11, /15), so
evaluations on the same object may conflict ([intro.races]). -/
def Conversion.accesses (_c : Conversion) : Member := .p

/-- Two evaluations of conversion functions on the same object access the same member,
so they conflict unless they happen-before each other. -/
theorem Conversion.mayConflict (_c1 _c2 : Conversion) : _c1.accesses = _c2.accesses := rfl

/-- [out.ptr.t]/5, [inout.ptr.t]/5: evaluations of the conversion functions on the same
object may conflict; unsynchronized concurrent evaluations that are not ordered by
happens-before are a data race ([intro.races]), which is undefined behavior. -/
def conversionRaceBehavior (concurrent : Bool) (happensBefore : Bool) : BehaviorClass :=
  if concurrent && !happensBefore then .undefined else .defined

/-- Two concurrent evaluations not ordered by happens-before: undefined behavior. -/
theorem conversionRace_conflict (_c1 _c2 : Conversion) (hc : concurrent = true) (hh : happensBefore = false) :
    conversionRaceBehavior concurrent happensBefore = .undefined := by
  simp [conversionRaceBehavior, hc, hh]

/-- Evaluations that are ordered by happens-before, or not concurrent, are fine: the
`noexcept` conversion functions themselves have defined behavior. -/
theorem conversionRace_ordered (concurrent : Bool) (hh : happensBefore = true) :
    conversionRaceBehavior concurrent happensBefore = .defined := by
  simp [conversionRaceBehavior, hh]

theorem conversionRace_sequential (h : concurrent = false) (hb : Bool) :
    conversionRaceBehavior concurrent hb = .defined := by
  simp [conversionRaceBehavior, h]

/-- The destructor reads `p` too: a modification of `*v` concurrent with the destruction
of the adaptor is the conflicting access the remark has in mind. -/
theorem conversionRace_destructor (hc : concurrent = true) : conversionRaceBehavior concurrent false = .undefined :=
  conversionRace_conflict .voidPtrStar .voidPtrStar hc rfl

/-! ## `SP`, `POINTER_OF_OR` and the forms of the destructor ([out.ptr.t]/8–9, [inout.ptr.t]/9–11) -/

/-- `POINTER_OF_OR(Smart, Pointer)` ([memory.general]): `Smart::pointer` if `Smart` has a
`pointer` member, otherwise `Pointer`. -/
def POINTER_OF_OR (smartHasPointer : Bool) (smartPointer P : CppType) : CppType :=
  if smartHasPointer then smartPointer else P

/-- `POINTER_OF(Smart)` as used by `out_ptr` / `inout_ptr` when `Pointer` is `void`
([out.ptr]/1, [inout.ptr]/1): `Smart::pointer`. -/
def POINTER_OF (smartPointer : CppType) : CppType := smartPointer

/-- The `Pointer` template argument of the `out_ptr_t` / `inout_ptr_t` object returned by
`out_ptr<Pointer>(s, args...)` / `inout_ptr<Pointer>(s, args...)`: `Pointer` if it is not
`void`, otherwise `POINTER_OF(Smart)` ([out.ptr]/1, [inout.ptr]/1). -/
def ptrTemplateArg (isVoid : Bool) (P smartPointer : CppType) : CppType :=
  if isVoid then POINTER_OF smartPointer else P

theorem ptrTemplateArg_of_void (P smartPointer : CppType) : ptrTemplateArg true P smartPointer = smartPointer := by
  simp [ptrTemplateArg, POINTER_OF]

theorem ptrTemplateArg_of_nonvoid (P smartPointer : CppType) : ptrTemplateArg false P smartPointer = P := by
  simp [ptrTemplateArg]

/-- The conversion `static_cast<SP>(p)` of the stored `Pointer p` to `SP`
([out.ptr.t]/9, [inout.ptr.t]/11): a pointer conversion; a null `p` converts to the
null `SP`. -/
structure SPConv where
  /-- `static_cast<SP>(p)`. -/
  conv : Addr → Addr
  /-- The null pointer converts to the null pointer. -/
  conv_null : conv 0 = 0
  /-- A non-null pointer converts to a non-null pointer ([conv.ptr]). -/
  conv_nonnull : ∀ p, p ≠ 0 → conv p ≠ 0

/-- The forms of the destructor of `out_ptr_t` ([out.ptr.t]/9): `s.reset(static_cast<SP>(p), args...)`
if well-formed; otherwise `s = Smart(static_cast<SP>(p), args...)` if
`is_constructible_v<Smart, SP, Args...>` is `true`; otherwise the program is ill-formed. -/
inductive DtorForm where
  /-- `if (p) s.reset(static_cast<SP>(p), std::forward<Args>(args)...)`. -/
  | reset
  /-- `if (p) s = Smart(static_cast<SP>(p), std::forward<Args>(args)...)`. -/
  | construct
  deriving Repr, DecidableEq, Inhabited

/-- Which form applies: `reset` if `s.reset(SP, args...)` is well-formed, else `Smart(SP, args...)`
if constructible, else ill-formed. -/
def DtorForm.of (resetWF constructible : Bool) : Except CppStd.Conformance DtorForm :=
  if resetWF then .ok .reset else if constructible then .ok .construct else .error .illFormed

theorem DtorForm.of_reset (rw : Bool) (c : Bool) (h : rw = true) : DtorForm.of rw c = .ok .reset := by
  simp [DtorForm.of, h]

theorem DtorForm.of_construct (rw : Bool) (h : rw = false) (c : Bool) (hc : c = true) :
    DtorForm.of rw c = .ok .construct := by
  simp [DtorForm.of, h, hc]

theorem DtorForm.of_illFormed (rw : Bool) (h : rw = false) (c : Bool) (hc : c = false) :
    DtorForm.of rw c = .error .illFormed := by
  simp [DtorForm.of, h, hc]

/-- The destructor of `out_ptr_t` in either form ([out.ptr.t]/9): `if (p)` tests `p`
itself, the smart pointer is given `static_cast<SP>(p)`; `s.reset(q, args...)` owns `q`
when `q != nullptr`, and so does `Smart(q, args...)`. -/
def outPtrDestroyForm (k : DtorForm) (sp : SPConv) (s : Smart) (st : Storage) : Smart :=
  if st.p ≠ 0 then
    match k with
    | .reset => s.reset (sp.conv st.p)
    | .construct => ⟨sp.conv st.p, true⟩
  else s

/-- The `reset` form with `SP = Pointer` is the destructor of `Adapt.lean`. -/
theorem outPtrDestroyForm_reset (s : Smart) (st : Storage) :
    outPtrDestroyForm .reset ⟨id, rfl, fun _ h => h⟩ s st = outPtrDestroy s st := by
  simp only [outPtrDestroyForm, outPtrDestroy]
  split
  · rfl
  · rfl

/-- Both forms give `s` ownership of the non-null `static_cast<SP>(p)` and leave it alone
otherwise; they differ only in whether the arguments are forwarded to a `reset` call or
to a constructor. -/
theorem outPtrDestroyForm_agree (sp : SPConv) (s : Smart) (st : Storage) :
    outPtrDestroyForm .reset sp s st = outPtrDestroyForm .construct sp s st := by
  simp only [outPtrDestroyForm]
  split
  · rename_i h
    exact Smart.reset_of_nonnull _ (sp.conv_nonnull _ h)
  · rfl

/-- The ownership group of `shared_ptr(Y* p)`: it owns `p` and releases it with
`delete p` ([util.smartptr.shared.const]/4, /7; the group `reset(Y* p)` creates). -/
def Ctrl.deleteOf (p : Addr) : Ctrl := { owned := p, release := [.delete p] }

/-- [out.ptr.t]/3 (note): it is typically a user error to reset a `shared_ptr` without
specifying a deleter, since `shared_ptr` will replace a custom deleter upon usage of
`reset`: after `s.reset(p)` on a `shared_ptr` owning `q` with deleter `d`, the new
ownership group releases with `delete p` and stores no deleter. -/
theorem sharedPtr_reset_replaces_deleter (w : World) (i : Nat) (q : Addr) (_d : Deleter) (g p : Addr)
    (hwf : WF w) (hi : i < w.vars.length) (hv : w.var? i = some (.shared ⟨q, some g⟩)) :
    (resetPtr w i p (Ctrl.deleteOf p) none).world.ctrl? w.fresh = some (Ctrl.deleteOf p) ∧
      ptrAt (resetPtr w i p (Ctrl.deleteOf p) none).world i = ⟨p, some w.fresh⟩ := by
  have hg : g ∈ w.ctrls.map Prod.fst := hwf _ (var?_mem hv) g (by
    show g ∈ some g
    simp)
  have hne : g ≠ w.fresh := fun h => not_mem_of_fresh_lt (h ▸ Nat.le_refl w.fresh) hg
  simp only [resetPtr, ctorOwns, ptrAt, hv, Option.map_some, Option.getD_some,
    enableSharedFromThis_nothing _ _ _ false (by simp)]
  have hctrl : ((w.addCtrl (Ctrl.deleteOf p)).1.setVar i (Var.shared ⟨p, some w.fresh⟩)).ctrl? w.fresh
      = some (Ctrl.deleteOf p) := by
    rw [ctrl?_setVar]
    exact ctrl?_addCtrl_self w _
  refine ⟨?_, ?_⟩
  · show (((w.addCtrl (Ctrl.deleteOf p)).1.setVar i (Var.shared ⟨p, some w.fresh⟩)).release g).1.ctrl? w.fresh = _
    unfold World.release
    split
    · split
      · split
        · split
          · rw [ctrl?_eraseCtrl_ne _ g w.fresh (Ne.symm hne), hctrl]
          · rw [hctrl]
        · split
          · rw [ctrl?_retire_ne _ g w.fresh (Ne.symm hne), ctrl?_eraseCtrl_ne _ g w.fresh (Ne.symm hne), hctrl]
          · rw [ctrl?_retire_ne _ g w.fresh (Ne.symm hne), hctrl]
      · rw [hctrl]
    · rw [hctrl]
  · show ptrAt (((w.addCtrl (Ctrl.deleteOf p)).1.setVar i (Var.shared ⟨p, some w.fresh⟩)).release g).1 i = _
    rw [ptrAt_release]
    show ptrAt ((w.addCtrl (Ctrl.deleteOf p)).1.setVar i (Var.shared ⟨p, some w.fresh⟩)) i = _
    have hi' : i < (w.addCtrl (Ctrl.deleteOf p)).1.vars.length := hi
    rw [ptrAt_setVar_eq _ i _ hi']
    rfl

/-- The forms of the destructor of `inout_ptr_t` ([inout.ptr.t]/11): `s = Smart(static_cast<SP>(p), args...)`
if `is_pointer_v<Smart>`; otherwise the release-statement followed by `if (p) s.reset(static_cast<SP>(p), args...)`
if well-formed; otherwise the release-statement followed by `if (p) s = Smart(static_cast<SP>(p), args...)`
if `is_constructible_v<Smart, SP, Args...>`; otherwise ill-formed. -/
inductive InoutDtorForm where
  /-- `Smart` is a pointer type: `s = Smart(static_cast<SP>(p), args...)`, unconditionally. -/
  | rawPointer
  /-- `release-statement; if (p) s.reset(static_cast<SP>(p), args...)`. -/
  | reset
  /-- `release-statement; if (p) s = Smart(static_cast<SP>(p), args...)`. -/
  | construct
  deriving Repr, DecidableEq, Inhabited

/-- [inout.ptr.t]/10: `release-statement` is `s.release()` if the implementation does not
call `s.release()` in the constructor, otherwise it is empty. -/
def releaseStatement (s : Smart) (callRelease : Bool) : Smart :=
  if callRelease then s else (s.release).1

/-- `s.release()` is called exactly once: in the constructor or in the destructor. -/
def releaseCalls (callRelease : Bool) : Nat :=
  (if callRelease then 1 else 0) + (if callRelease then 0 else 1)

theorem releaseCalls_eq_one (callRelease : Bool) : releaseCalls callRelease = 1 := by
  cases callRelease <;> rfl

/-- The destructor of `inout_ptr_t` in the three forms ([inout.ptr.t]/11), with the
release-statement applied first (it is empty when `s.release()` was called in the
constructor). -/
def inoutPtrDestroyForm (k : InoutDtorForm) (sp : SPConv) (s : Smart) (st : Storage) (callRelease : Bool) : Smart :=
  let s1 := releaseStatement s callRelease
  match k with
  | .rawPointer => ⟨sp.conv st.p, s1.owns⟩
  | .reset => if st.p ≠ 0 then s1.reset (sp.conv st.p) else s1
  | .construct => if st.p ≠ 0 then ⟨sp.conv st.p, true⟩ else s1

/-- For a smart pointer `Smart` the `reset` form with `SP = Pointer` is the destructor of
`Adapt.lean`. -/
theorem inoutPtrDestroyForm_reset (s : Smart) (st : Storage) (callRelease : Bool) :
    inoutPtrDestroyForm .reset ⟨id, rfl, fun _ h => h⟩ s st callRelease = inoutPtrDestroy s st callRelease := by
  simp only [inoutPtrDestroyForm, inoutPtrDestroy, releaseStatement]
  split
  · rfl
  · rfl

/-- The `reset` and `Smart(...)` forms agree on a smart pointer. -/
theorem inoutPtrDestroyForm_agree (sp : SPConv) (s : Smart) (st : Storage) (callRelease : Bool) :
    inoutPtrDestroyForm .reset sp s st callRelease = inoutPtrDestroyForm .construct sp s st callRelease := by
  simp only [inoutPtrDestroyForm]
  split
  · rename_i h
    exact Smart.reset_of_nonnull _ (sp.conv_nonnull _ h)
  · rfl

/-- The release-statement leaves `s` empty ([unique.ptr.single.mod]/6), so after the
destructor `s` owns only what the function stored. -/
theorem inoutPtrDestroyForm_owns (sp : SPConv) (s : Smart) (st : Storage) (callRelease : Bool)
    (hs : s.owns = false) (k : InoutDtorForm) (hk : k ≠ .rawPointer) :
    (inoutPtrDestroyForm k sp s st callRelease).owns = decide (st.p ≠ 0) := by
  cases k with
  | reset =>
      simp only [inoutPtrDestroyForm, releaseStatement]
      split
      · rename_i h
        simp only [Smart.reset, decide_eq_true (sp.conv_nonnull _ h), decide_eq_true h]
      · rename_i h
        have h0 : st.p = 0 := by
          cases hd : st.p with
          | zero => rfl
          | succ n =>
              rw [hd] at h
              exact absurd (Nat.succ_ne_zero n) h
        rw [decide_eq_false (fun h1 => h1 h0)]
        cases callRelease <;> simp [hs, Smart.release]
  | construct =>
      simp only [inoutPtrDestroyForm, releaseStatement]
      split
      · rename_i h
        simp only [decide_eq_true h]
      · rename_i h
        have h0 : st.p = 0 := by
          cases hd : st.p with
          | zero => rfl
          | succ n =>
              rw [hd] at h
              exact absurd (Nat.succ_ne_zero n) h
        rw [decide_eq_false (fun h1 => h1 h0)]
        cases callRelease <;> simp [hs, Smart.release]
  | rawPointer => exact absurd rfl hk

/-- [inout.ptr.t]/7 (remark): an implementation can call `s.release()` in the
constructor, or in the destructor. The end state of `s` does not depend on that
choice: `s` is released exactly once, and the pointer the function leaves in `p` is
what `s` owns afterwards. -/
theorem inoutPtr_strategy_independent (s : Smart) (f : Storage → Storage) :
    inoutPtr s f true = inoutPtr s f false := by
  simp only [inoutPtr, inoutPtr_init_storage]
  unfold inoutPtrDestroy
  simp only [inoutPtrInit, Smart.release]
  split
  · rfl
  · rfl

/-! ## The conversion functions ([out.ptr.t]/10–17, [inout.ptr.t]/12–19) -/

/-- The pointer value `v` returned by a conversion function: the initial `*v` and the
effect of a modification `*v = x` on the adaptor's storage. -/
structure View where
  /-- The initial `*v`. -/
  deref : Addr
  /-- A modification of `*v`. -/
  write : Addr → Storage

/-- `constexpr operator Pointer*() const noexcept` returns `addressof(const_cast<Pointer&>(p))`
([out.ptr.t]/11, [inout.ptr.t]/13): `*v` is `p` and `*v = x` modifies `p`. -/
def pointerStarView (st : Storage) : View := ⟨st.p, fun x => ⟨x⟩⟩

/-- `operator void**() const noexcept` returns a `void* v` ([out.ptr.t]/15, [inout.ptr.t]/17]):
the initial `*v` is `static_cast<void*>(p)`, and a modification of `*v` modifies `p`
(the strategy `reinterpret_cast<void**>(static_cast<Pointer*>(*this))` of the note
[out.ptr.t]/17 is exactly this view). -/
def voidStarView (st : Storage) : View := ⟨st.p, fun x => ⟨x⟩⟩

/-- `static_cast<void*>(p)`: the address, conversion to `void*` being the identity on
pointer values ([conv.ptr]). -/
def toVoid (a : Addr) : Addr := a

theorem pointerStarView_returns (st : Storage) : (pointerStarView st).deref = st.p := rfl

theorem pointerStarView_write (st : Storage) (x : Addr) : ((pointerStarView st).write x).p = x := rfl

/-- [out.ptr.t]/15 first bullet, [inout.ptr.t]/17: the initial `*v` is equivalent to
`static_cast<void*>(p)`. -/
theorem voidStarView_initial (st : Storage) : (voidStarView st).deref = toVoid st.p := rfl

/-- [out.ptr.t]/15 second bullet, [inout.ptr.t]/17: a modification of `*v` that is not
followed by a modification of `*this` affects the value of `p` during the destruction
of `*this`: `static_cast<void*>(p) == *v` then. -/
theorem voidStarView_modification (st : Storage) (x : Addr) : ((voidStarView st).write x).p = x := rfl

/-- The destruction of the adaptor sees the modified `p`: it resets `s` with the value
written through `v` when it is non-null. -/
theorem outPtr_of_voidStarView (s : Smart) (st : Storage) (x : Addr) (hx : x ≠ 0) :
    outPtrDestroy s ((voidStarView st).write x) = ⟨x, true⟩ :=
  outPtrDestroy_of_set s _ (by rw [voidStarView_modification]; exact hx)

/-- ... and leaves `s` alone when `null` was written through `v`. -/
theorem outPtr_of_voidStarView_null (s : Smart) (st : Storage) :
    outPtrDestroy s ((voidStarView st).write 0) = s :=
  outPtrDestroy_of_null s _ (by rw [voidStarView_modification])

/-- [out.ptr.t]/12, /14 (also [inout.ptr.t]/14, /16): the constraints of
`operator void**()`: `is_same_v<Pointer, void*>` is `false` and `is_pointer_v<Pointer>`
is `true`: `Pointer` is a pointer type other than `void*`. -/
def VoidStarConstraint (F : TypeFacts) (P : Nat) : Prop := F.isVoidPtr P = false ∧ F.isPointerType P = true

/-- [out.ptr.t]/10, /14 (also [inout.ptr.t]/12, /16): the preconditions of the conversion
functions: `operator void**()` has not been called on `*this` before `operator Pointer*()`,
and vice versa. -/
def Conversion.expects (c : Conversion) (calledBefore : List Conversion) : Prop :=
  c = .pointerStar ∧ .voidPtrStar ∉ calledBefore ∨ c = .voidPtrStar ∧ .pointerStar ∉ calledBefore

theorem Conversion.expects_nil (c : Conversion) : c.expects [] := by
  cases c <;> simp [Conversion.expects]

theorem Conversion.expects_both : ¬ (Conversion.pointerStar.expects [.voidPtrStar] ∧ Conversion.voidPtrStar.expects [.pointerStar]) := by
  simp [Conversion.expects]

/-- [out.ptr.t]/16, [inout.ptr.t]/18 (remarks): accessing `*v` outside the lifetime of
`*this` has undefined behavior. -/
def viewAccessBehavior (inLifetime : Bool) : BehaviorClass :=
  if inLifetime then .defined else .undefined

theorem viewAccessBehavior_outside (h : inLifetime = false) : viewAccessBehavior inLifetime = .undefined := by
  simp [viewAccessBehavior, h]

theorem viewAccessBehavior_inside (h : inLifetime = true) : viewAccessBehavior inLifetime = .defined := by
  simp [viewAccessBehavior, h]

end Adapt

end CppStd.Memory.Part03

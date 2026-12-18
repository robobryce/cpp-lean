import CppStd.Numerics.Part04.Store

/-!
# [valarray.sub] and the reference templates

`slice_array` ([template.slice.array]), `gslice_array`
([template.gslice.array]), `mask_array` ([template.mask.array]) and
`indirect_array` ([template.indirect.array]). The draft specifies the four
templates with the same wording, so their members are specified once, over
a `Selector`, and instantiated for each template.
-/

namespace CppStd.Numerics.Part04

/-! ## [valarray.sub]: const subscripts -/

namespace Valarray
variable {T : Type}

/-- [valarray.sub]/2, /4, /6, /8 `valarray operator[](sel) const` for a
`slice`, `gslice`, `valarray<bool>` or `valarray<size_t>` argument: a new
`valarray` containing those elements of the controlled sequence designated
by the argument. /1: the selected elements shall exist (else undefined). -/
def subscriptConst (v : Valarray T) (sel : Selector) : Outcome (Valarray T) :=
  v.select sel.indices

/-- [valarray.sub]/1: the const versions return the subset as a new array
whose length is the number of selected elements. -/
theorem subscriptConst_size (v : Valarray T) (sel : Selector) (r : Valarray T)
    (h : v.subscriptConst sel = .ok r) : r.size = sel.indices.length := by
  unfold subscriptConst select Outcome.expects at h
  split at h
  · rename_i hc
    cases h
    exact size_pick v _ (of_decide_eq_true hc)
  · cases h

/-- [valarray.sub]/1: selecting an element that does not exist is undefined
behavior. -/
theorem subscriptConst_undefined (v : Valarray T) (sel : Selector) (i : Nat)
    (hi : i ∈ sel.indices) (hv : v.size ≤ i) : v.subscriptConst sel = .undefined := by
  unfold subscriptConst select Outcome.expects
  have : ¬ v.HasAll sel.indices := fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (h i hi) hv)
  simp [this]

/-- A `valarray<char>` built from a string literal, as in the examples of
[valarray.sub]. -/
def ofString (s : String) : Valarray Char := ⟨s.toList⟩

/-- [valarray.sub] examples: `v0`. -/
def v0 : Valarray Char := ofString "abcdefghijklmnop"

/-- [valarray.sub]/2 example. -/
example : (v0.subscriptConst (.slice (.ofArgs 2 5 3))).result? = some (ofString "cfilo") := by
  decide

/-- [valarray.sub]/4 example. -/
example : (v0.subscriptConst (.gslice (.ofArgs 3 ⟨[2, 3]⟩ ⟨[7, 2]⟩))).result?
    = some (ofString "dfhkmo") := by decide

/-- [valarray.sub]/6 example. -/
example : (v0.subscriptConst (.mask ⟨[false, false, true, true, false, true]⟩)).result?
    = some (ofString "cdf") := by decide

/-- [valarray.sub]/8 example. -/
example : (v0.subscriptConst (.indirect ⟨[7, 5, 2, 3, 8]⟩)).result?
    = some (ofString "hfcdi") := by decide

end Valarray

/-! ## Preconditions on the selector of a reference template -/

/-- The undefined-behavior conditions the draft attaches to the selector of
a non-const subset:
* [class.gslice.overview]/6: a degenerate `gslice` (one in which an address
  is repeated) used as the argument of the non-const `operator[]`;
* [indirect.array.assign]/2, [indirect.array.comp.assign]/2: an
  `indirect_array` specifying an element more than once.
A `slice` with stride 0 and length > 1 also repeats an index, but the draft
places no requirement on it, so no condition is imposed here. Mask indices
are always distinct (`maskIndices_nodup`). -/
def Selector.Unambiguous : Selector → Prop
  | .slice _ => True
  | .gslice g => g.Valid ∧ ¬ g.Degenerate
  | .mask _ => True
  | .indirect i => (indirectIndices i).Nodup

/-- [indirect.array.comp.assign]/2: Decidability/instance for the preceding declaration. -/
instance : (sel : Selector) → Decidable sel.Unambiguous
  | .slice _ => inferInstanceAs (Decidable True)
  | .gslice g => inferInstanceAs (Decidable (g.Valid ∧ ¬ g.Degenerate))
  | .mask _ => inferInstanceAs (Decidable True)
  | .indirect i => inferInstanceAs (Decidable (indirectIndices i).Nodup)

/-- For generalized slices, masks and indirections an unambiguous selector
designates pairwise distinct elements. -/
theorem Selector.Unambiguous.nodup : ∀ {sel : Selector}, sel.Unambiguous →
    (∀ s, sel ≠ .slice s) → sel.indices.Nodup
  | .slice s, _, hs => absurd rfl (hs s)
  | .gslice g, h, _ => by
    have := h.2
    simp only [Gslice.Degenerate, Classical.not_not] at this
    exact this
  | .mask m, _, _ => maskIndices_nodup m
  | .indirect _, h, _ => h

/-- [indirect.array.assign]/3 example: `{2, 3, 1, 4, 4}` specifies element 4
twice, so `a[indirect] = b` has undefined behavior. -/
example : ¬ (Selector.indirect ⟨[2, 3, 1, 4, 4]⟩).Unambiguous := by decide

/-- [class.gslice.overview]/5 example: strides `{1, 1, 1}` give a
degenerate slice, which may not be used with the non-const subscript. -/
example : ¬ (Selector.gslice (.ofArgs 3 ⟨[2, 4, 3]⟩ ⟨[1, 1, 1]⟩)).Unambiguous := by decide

/-- [class.gslice.overview]/3 example is not degenerate. -/
example : (Selector.gslice Gslice.example3).Unambiguous := by decide

/-! ## The operations of the reference templates on the value of the array -/

namespace Valarray
variable {T : Type}

/-- The common precondition of every assignment through a reference
template: the selected elements exist ([valarray.sub]/1) and the selector
is unambiguous ([class.gslice.overview]/6, [indirect.array.assign]/2,
[indirect.array.comp.assign]/2). -/
def SubsetOk (v : Valarray T) (sel : Selector) : Prop :=
  v.HasAll sel.indices ∧ sel.Unambiguous

/-- [indirect.array.comp.assign]/2: Decidability/instance for the preceding declaration. -/
instance (v : Valarray T) (sel : Selector) : Decidable (v.SubsetOk sel) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- [slice.arr.assign]/1, [gslice.array.assign]/1, [mask.array.assign]/1,
[indirect.array.assign]/1–2 `void operator=(const valarray<T>&) const`:
assigns the values of the argument array elements to the selected elements
of the `valarray<T>` object referred to; `this` is the value of that
object, the result its new value. The draft does not say what happens when
the argument has fewer elements than are selected; here the surplus
selected elements are left unchanged. -/
def subsetAssign (this : Valarray T) (sel : Selector) (arg : Valarray T) :
    Outcome (Valarray T) :=
  Outcome.expects (decide (this.SubsetOk sel)) (.ok (this.assignAt sel.indices arg.elems))

/-- [slice.arr.comp.assign]/1, [gslice.array.comp.assign]/1,
[mask.array.comp.assign]/1, [indirect.array.comp.assign]/1–2
`void operator@=(const valarray<T>&) const`: applies the indicated
operation to the elements of the argument array and the selected elements
of the object referred to. `none` when `T` does not support the operation
(the member cannot be instantiated). -/
def subsetCompoundAssign (E : ElementType T) (o : BinaryOp) (this : Valarray T)
    (sel : Selector) (arg : Valarray T) : Option (Outcome (Valarray T)) :=
  (E.compound o).map (fun f =>
    Outcome.expects (decide (this.SubsetOk sel))
      (.ok (this.modifyAt sel.indices (arg.elems.map (fun y x => f x y)))))

/-- [slice.arr.fill]/1, [gslice.array.fill]/1, [mask.array.fill]/1,
[indirect.array.fill]/1 `void operator=(const T&) const`: assigns the value
of its argument to the selected elements of the object referred to. -/
def subsetFill (this : Valarray T) (sel : Selector) (c : T) : Outcome (Valarray T) :=
  Outcome.expects (decide (this.SubsetOk sel)) (.ok (this.fillAt sel.indices c))

/-- [slice.arr.assign]/1 etc. `const X_array& operator=(const X_array&) const`:
assigns the values of the elements selected by the argument reference
object (which refers to an array with value `other` through `osel`) to the
elements selected by `*this`. -/
def subsetAssignFrom (this : Valarray T) (sel : Selector) (other : Valarray T)
    (osel : Selector) : Outcome (Valarray T) :=
  (other.subscriptConst osel).bind (fun arg => this.subsetAssign sel arg)

/-- Reference semantics ([template.slice.array.overview]/2 etc.): elements
that are not selected keep their value under assignment. -/
theorem subsetAssign_unselected (this : Valarray T) (sel : Selector) (arg r : Valarray T)
    (h : this.subsetAssign sel arg = .ok r) (i : Nat) (hi : i ∉ sel.indices) :
    r.get? i = this.get? i := by
  unfold subsetAssign Outcome.expects at h
  split at h
  · cases h; exact get?_modifyAt_of_not_mem _ _ _ _ hi
  · cases h

/-- Reference semantics: unselected elements keep their value under `fill`. -/
theorem subsetFill_unselected (this : Valarray T) (sel : Selector) (c : T) (r : Valarray T)
    (h : this.subsetFill sel c = .ok r) (i : Nat) (hi : i ∉ sel.indices) :
    r.get? i = this.get? i := by
  unfold subsetFill Outcome.expects at h
  split at h
  · cases h; exact get?_modifyAt_of_not_mem _ _ _ _ hi
  · cases h

/-- Reference semantics: unselected elements keep their value under
compound assignment. -/
theorem subsetCompoundAssign_unselected (E : ElementType T) (o : BinaryOp)
    (this : Valarray T) (sel : Selector) (arg r : Valarray T)
    (h : this.subsetCompoundAssign E o sel arg = some (.ok r)) (i : Nat)
    (hi : i ∉ sel.indices) : r.get? i = this.get? i := by
  simp only [subsetCompoundAssign, Option.map_eq_some_iff] at h
  obtain ⟨f, _, h⟩ := h
  unfold Outcome.expects at h
  split at h
  · cases h; exact get?_modifyAt_of_not_mem _ _ _ _ hi
  · cases h

/-- [class.gslice.overview]/6, [indirect.array.assign]/2: assignment
through an ambiguous selector is undefined behavior. -/
theorem subsetAssign_ambiguous (this : Valarray T) (sel : Selector) (arg : Valarray T)
    (h : ¬ sel.Unambiguous) : this.subsetAssign sel arg = .undefined := by
  have : ¬ this.SubsetOk sel := fun hs => h hs.2
  simp [subsetAssign, Outcome.expects, this]

/-- [indirect.array.comp.assign]/2, [class.gslice.overview]/6: compound
assignment through an ambiguous selector is undefined behavior. -/
theorem subsetCompoundAssign_ambiguous (E : ElementType T) (o : BinaryOp) (this : Valarray T)
    (sel : Selector) (arg : Valarray T) (f : T → T → T) (hf : E.compound o = some f)
    (h : ¬ sel.Unambiguous) : this.subsetCompoundAssign E o sel arg = some .undefined := by
  have : ¬ this.SubsetOk sel := fun hs => h hs.2
  simp [subsetCompoundAssign, hf, Outcome.expects, this]

/-- [valarray.sub]/3 example: `v0[slice(2, 5, 3)] = v1`. -/
example : (v0.subsetAssign (.slice (.ofArgs 2 5 3)) (ofString "ABCDE")).result?
    = some (ofString "abAdeBghCjkDmnEp") := by decide

/-- [valarray.sub]/5 example: `v0[gslice(3, len, str)] = v1`. -/
example : (v0.subsetAssign (.gslice (.ofArgs 3 ⟨[2, 3]⟩ ⟨[7, 2]⟩)) (ofString "ABCDEF")).result?
    = some (ofString "abcAeBgCijDlEnFp") := by decide

/-- [valarray.sub]/7 example: `v0[valarray<bool>(vb, 6)] = v1`. -/
example : (v0.subsetAssign (.mask ⟨[false, false, true, true, false, true]⟩)
    (ofString "ABC")).result? = some (ofString "abABeCghijklmnop") := by decide

/-- [valarray.sub]/9 example: `v0[valarray<size_t>(vi, 5)] = v1`. -/
example : (v0.subsetAssign (.indirect ⟨[7, 5, 2, 3, 8]⟩) (ofString "ABCDE")).result?
    = some (ofString "abCDeBgAEjklmnop") := by decide

/-- [indirect.array.assign]/3 example: `a[indirect] = b` with
`indirect = {2, 3, 1, 4, 4}`, `a` ten zeros and `b` five ones results in
undefined behavior. -/
example : ((ofValue (0 : Nat) 10).subsetAssign (.indirect ⟨[2, 3, 1, 4, 4]⟩)
    (ofValue 1 5)).behavior = .undefined := by decide

/-- [template.slice.array.overview]/2 example: `a[slice(1, 5, 3)] = b`
assigns the elements of `b` to elements 1, 4, …, 13 of `a`. -/
example : ((ofValue 0 15).subsetAssign (.slice (.ofArgs 1 5 3)) ⟨[1, 2, 3, 4, 5]⟩).result?
    = some ⟨[0, 1, 0, 0, 2, 0, 0, 3, 0, 0, 4, 0, 0, 5, 0]⟩ := by decide

/-- [template.mask.array.overview]/2: `a[mask] = b` assigns the elements of
`b` to the masked elements of `a`. -/
example : ((ofValue 0 5).subsetAssign (.mask ⟨[true, false, false, true]⟩) ⟨[7, 8]⟩).result?
    = some ⟨[7, 0, 0, 8, 0]⟩ := by decide

/-- [slice.arr.fill]/1 example. -/
example : (v0.subsetFill (.slice (.ofArgs 0 4 5)) '-').result?
    = some (ofString "-bcde-ghij-lmno-") := by decide

end Valarray

/-! ## The reference templates as objects -/

/-- [valarray.sub]/1, [template.slice.array.overview]/2,
[template.gslice.array.overview]/2, [template.mask.array.overview]/2,
[template.indirect.array.overview]/2: an object of a reference template:
it "holds references to elements of the controlled sequence" — the array
referred to, the storage generation the references were taken from, and the
selector. -/
structure SubsetRef where
  array : ArrayId
  generation : Nat
  selector : Selector
  deriving Repr, DecidableEq

/-- [template.slice.array.overview], [template.gslice.array.overview],
[template.mask.array.overview], [template.indirect.array.overview]: the
four helper templates. -/
inductive RefTemplate where
  | sliceArray
  | gsliceArray
  | maskArray
  | indirectArray
  deriving Repr, DecidableEq

/-- The template's name. -/
def RefTemplate.name : RefTemplate → String
  | .sliceArray => "slice_array"
  | .gsliceArray => "gslice_array"
  | .maskArray => "mask_array"
  | .indirectArray => "indirect_array"

/-- [template.*.array.overview]/1: the subscript operator each helper
template is used by — the kind of selector it holds. -/
def RefTemplate.Holds : RefTemplate → Selector → Prop
  | .sliceArray, .slice _ => True
  | .gsliceArray, .gslice _ => True
  | .maskArray, .mask _ => True
  | .indirectArray, .indirect _ => True
  | _, _ => False

/-- [valarray.sub]/3, /5, /7, /9: the helper template returned by the
non-const `operator[]` for a given argument. -/
def Selector.template : Selector → RefTemplate
  | .slice _ => .sliceArray
  | .gslice _ => .gsliceArray
  | .mask _ => .maskArray
  | .indirect _ => .indirectArray

/-- [valarray.sub]/3: Supporting lemma for the preceding declaration (`Selector.template_holds`). -/
theorem Selector.template_holds (sel : Selector) : sel.template.Holds sel := by
  cases sel <;> trivial

/-- [template.slice.array.overview]/1: `slice_array<T>` — an object that
refers to a subset of an array specified by a `slice`. -/
abbrev SliceArray := { r : SubsetRef // RefTemplate.sliceArray.Holds r.selector }
/-- [template.gslice.array.overview]/1: `gslice_array<T>`. -/
abbrev GsliceArray := { r : SubsetRef // RefTemplate.gsliceArray.Holds r.selector }
/-- [template.mask.array.overview]/1: `mask_array<T>`. -/
abbrev MaskArray := { r : SubsetRef // RefTemplate.maskArray.Holds r.selector }
/-- [template.indirect.array.overview]/1: `indirect_array<T>`. -/
abbrev IndirectArray := { r : SubsetRef // RefTemplate.indirectArray.Holds r.selector }

/-- The members in the synopsis of each reference template
([template.slice.array.overview], [template.gslice.array.overview],
[template.mask.array.overview], [template.indirect.array.overview]). -/
inductive RefMember where
  /-- `using value_type = T;` -/
  | valueType
  /-- `void operator=(const valarray<T>&) const;` -/
  | assignArray
  /-- `void operator@=(const valarray<T>&) const;` -/
  | compound (o : BinaryOp)
  /-- `X_array(const X_array&);` -/
  | copyCtor
  /-- `~X_array();` -/
  | dtor
  /-- `const X_array& operator=(const X_array&) const;` -/
  | copyAssign
  /-- `void operator=(const T&) const;` -/
  | fill
  /-- `X_array() = delete;` -/
  | defaultCtor
  deriving Repr, DecidableEq

/-- The synopsis shared by the four reference templates, in order. -/
def RefMember.synopsis : List RefMember :=
  [.valueType, .assignArray] ++ BinaryOp.all.map .compound ++
    [.copyCtor, .dtor, .copyAssign, .fill, .defaultCtor]

/-- Whether a member is usable: the default constructor is deleted. -/
def RefMember.deleted : RefMember → Bool
  | .defaultCtor => true
  | _ => false

/-- Whether a member function is `const`-qualified: all assignments are,
since they modify the array referred to, not the reference object. -/
def RefMember.constQualified : RefMember → Bool
  | .assignArray | .compound _ | .copyAssign | .fill => true
  | _ => false

/-- The synopsis has 17 members, ten of them compound assignments, and
exactly one deleted member. -/
example : RefMember.synopsis.length = 17 ∧
    (RefMember.synopsis.filter RefMember.deleted) = [.defaultCtor] := by decide

/-- `value_type` of `X_array<T>` is `T`. -/
def RefTemplate.valueType (_ : RefTemplate) (T : CppType) : CppType := T

namespace Store
variable {T : Type}

/-- [valarray.sub]/3, /5, /7, /9 the non-const `operator[]`: returns an
object that holds references to the elements of the controlled sequence
selected by the argument. /1: the selected elements shall exist;
[class.gslice.overview]/6: a degenerate `gslice` argument is undefined
behavior. -/
def subscriptRef (s : Store T) (a : ArrayId) (sel : Selector) : Outcome SubsetRef :=
  match s.objs a with
  | none => .undefined
  | some o =>
    Outcome.expects
      (decide (o.value.HasAll sel.indices) &&
        (match sel with | .gslice g => decide (g.Valid ∧ ¬ g.Degenerate) | _ => true))
      (.ok ⟨a, o.generation, sel⟩)

/-- [class.gslice.overview]/6: using a degenerate slice as the argument of
the non-const `operator[](const gslice&)` is undefined behavior. -/
theorem subscriptRef_degenerate (s : Store T) (a : ArrayId) (g : Gslice) (h : g.Degenerate) :
    s.subscriptRef a (.gslice g) = .undefined := by
  unfold subscriptRef
  split
  · rfl
  · simp [Outcome.expects, h]

/-- The references held by a reference-template object are valid under the
same rule as element references ([valarray.access]/5). -/
def RefValid (s : Store T) (r : SubsetRef) : Prop := s.Valid ⟨r.array, r.generation, 0⟩

/-- Run an operation on the value of the array a reference object refers
to, writing the result back to that array: the "reference semantics" of
[template.slice.array.overview]/2 and its siblings. Using references that
are no longer valid is undefined behavior. -/
def through (s : Store T) (r : SubsetRef) (op : Valarray T → Outcome (Valarray T)) :
    Outcome (Store T) :=
  match s.objs r.array with
  | none => .undefined
  | some o =>
    if o.generation = r.generation then (op o.value).map (fun v => s.write r.array v)
    else .undefined

/-- [slice.arr.assign]/1, [gslice.array.assign]/1, [mask.array.assign]/1,
[indirect.array.assign]/1–2 `void operator=(const valarray<T>&) const`. -/
def refAssign (s : Store T) (r : SubsetRef) (arg : Valarray T) : Outcome (Store T) :=
  s.through r (fun v => v.subsetAssign r.selector arg)

/-- [slice.arr.assign]/1, [gslice.array.assign]/1, [mask.array.assign]/1,
[indirect.array.assign]/1 `const X_array& operator=(const X_array&) const`:
assigns the values of the elements the argument refers to. -/
def refCopyAssign (s : Store T) (r other : SubsetRef) : Outcome (Store T) :=
  match s.objs other.array with
  | none => .undefined
  | some oo =>
    if oo.generation = other.generation then
      (oo.value.subscriptConst other.selector).bind (fun arg => s.refAssign r arg)
    else .undefined

/-- [slice.arr.comp.assign]/1, [gslice.array.comp.assign]/1,
[mask.array.comp.assign]/1, [indirect.array.comp.assign]/1–2
`void operator@=(const valarray<T>&) const`. -/
def refCompoundAssign (E : ElementType T) (o : BinaryOp) (s : Store T) (r : SubsetRef)
    (arg : Valarray T) : Option (Outcome (Store T)) :=
  (E.compound o).map (fun f => s.through r (fun v =>
    Outcome.expects (decide (v.SubsetOk r.selector))
      (.ok (v.modifyAt r.selector.indices (arg.elems.map (fun y x => f x y))))))

/-- [slice.arr.fill]/1, [gslice.array.fill]/1, [mask.array.fill]/1,
[indirect.array.fill]/1 `void operator=(const T&) const`. -/
def refFill (s : Store T) (r : SubsetRef) (c : T) : Outcome (Store T) :=
  s.through r (fun v => v.subsetFill r.selector c)

/-- `X_array(const X_array&)`: the copy refers to the same elements of the
same array. -/
def refCopy (r : SubsetRef) : SubsetRef := r

/-- Reference semantics: an operation through a reference object changes
only the array it refers to. -/
theorem through_other (s s' : Store T) (r : SubsetRef) (op : Valarray T → Outcome (Valarray T))
    (h : s.through r op = .ok s') (b : ArrayId) (hb : b ≠ r.array) : s'.objs b = s.objs b := by
  unfold through at h
  split at h
  · cases h
  · split at h
    · cases hop : op _ with
      | ok v => rw [hop] at h; cases h; exact set_other _ _ _ _ hb
      | undefined => rw [hop] at h; cases h
      | contractViolation => rw [hop] at h; cases h
    · cases h

/-- Reference semantics: after an operation through a reference object, the
array referred to has the value the operation computes from its old value,
and the references remain valid. -/
theorem through_value (s s' : Store T) (r : SubsetRef) (op : Valarray T → Outcome (Valarray T))
    (h : s.through r op = .ok s') :
    ∃ o v, s.objs r.array = some o ∧ op o.value = .ok v ∧
      s'.value? r.array = some v ∧ s'.RefValid r := by
  unfold through at h
  split at h
  · cases h
  · rename_i o ho
    split at h
    · rename_i hg
      cases hop : op o.value with
      | ok v =>
        rw [hop] at h; cases h
        exact ⟨o, v, ho, hop, by simp [value?, write, ho],
          ⟨{ o with value := v }, by simp [write, ho], hg⟩⟩
      | undefined => rw [hop] at h; cases h
      | contractViolation => rw [hop] at h; cases h
    · cases h

/-- [valarray.members]/16: after `resize` of the array, using a reference
object obtained earlier is undefined behavior. -/
theorem through_after_resize (s : Store T) (r : SubsetRef) (sz : Nat) (c : T)
    (op : Valarray T → Outcome (Valarray T)) (h : s.RefValid r) :
    (s.resize r.array sz c).through r op = .undefined := by
  obtain ⟨o, ho, hg⟩ := h
  simp only [] at ho hg
  unfold through
  simp only [resize, set_same, ho, Option.map_some]
  have : o.generation + 1 ≠ r.generation := by omega
  simp [this]

end Store

end CppStd.Numerics.Part04

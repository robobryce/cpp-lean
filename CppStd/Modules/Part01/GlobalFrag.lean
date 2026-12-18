import CppStd.Modules.Part01.Unit
import CppStd.Modules.Part01.Closure

/-!
# [module.global.frag]: global module fragment

The grammar of the `global-module-fragment`, the decl-reachability relation
among the declarations of one translation unit, and the discarding of
declarations of the global module fragment that are not decl-reachable from
the `declaration-seq` of the translation unit.
-/

namespace CppStd.Modules.Part01

/-! ## Grammar -/

/-- `global-module-fragment`: `module-keyword ; opt(declaration-seq)`. The
declaration-seq, if any, is consumed by the declaration parser of the
translation unit; here only the prefix is recognized. -/
def parseGlobalModuleFragment : List String → Option (List String)
  | "module" :: ";" :: rest => some rest
  | _ => none

#guard parseGlobalModuleFragment ["module", ";", "export", "module", "M", ";"] = some ["export", "module", "M", ";"]
#guard parseGlobalModuleFragment ["module", "M", ";"] = none

/-! ## [module.global.frag]/1 -/

/-- The declarations of the global module fragment of a translation unit. -/
def TranslationUnit.gmfDeclarations (u : TranslationUnit) : List Declaration := (u.gmf.getD [])

/-- [module.global.frag]/1: a global-module-fragment specifies the contents of
the global module fragment *for a module unit*; a translation unit with a
global module fragment shall contain a module-declaration. -/
def TranslationUnit.globalFragmentRequirement (u : TranslationUnit) : CppStd.Requirement :=
  ⟨u.gmf.isNone ∨ u.isModuleUnit, .illFormed⟩

/-- [module.global.frag]/1: the declarations of the global module fragment
provide declarations attached to the global module ([module.unit]/5). -/
def TranslationUnit.gmfAttachedRequirement (u : TranslationUnit) : CppStd.Requirement :=
  ⟨u.gmfDeclarations.all (·.attachesToGlobalModule), .illFormed⟩

instance (u : TranslationUnit) : Decidable u.globalFragmentRequirement.holds :=
  inferInstanceAs (Decidable (u.gmf.isNone ∨ u.isModuleUnit))

instance (u : TranslationUnit) : Decidable u.gmfAttachedRequirement.holds :=
  inferInstanceAs (Decidable (u.gmfDeclarations.all (·.attachesToGlobalModule) = true))

/-! ## [module.global.frag]/2: decl-reachability -/

/-- The unspecified choices of [module.global.frag]/2: whether references
through aliases, alias templates, `decltype-specifiers`, constant expressions
and splices are replaced before determining decl-reachability. -/
structure ReplacementPolicy where
  /-- Whether references to an `alias-declaration`, `typedef` declaration,
  `using-declaration` or `namespace-alias-definition` are replaced by the
  declarations they name. -/
  replaceAliases : Bool := false
  /-- Whether a `simple-template-id` naming an alias template is replaced by
  its denoted type. -/
  replaceAliasTemplates : Bool := false
  /-- Whether a `decltype-specifier` is replaced by its denoted type. -/
  replaceDecltype : Bool := false
  /-- Whether a non-value-dependent constant expression is replaced by the
  result of its constant evaluation. -/
  evaluateConstants : Bool := false
  /-- Whether a splice is replaced by the construct it designates. -/
  replaceSplices : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- [module.global.frag]/2: which of these replacements are performed is
unspecified. -/
def ReplacementPolicy.behavior (_r : ReplacementPolicy) : CppStd.BehaviorClass := .unspecified

/-- Whether any replacement is performed. -/
def ReplacementPolicy.any (r : ReplacementPolicy) : Bool :=
  r.replaceAliases || r.replaceAliasTemplates || r.replaceDecltype || r.evaluateConstants ||
    r.replaceSplices

/-- The entities named by a declaration, under a replacement policy. -/
def Declaration.namesUnder (r : ReplacementPolicy) (d : Declaration) : List EntityId :=
  d.names ++ (if r.any then d.namesAfterReplacement else [])

/-- The functions named by expressions of a declaration, under a replacement
policy. -/
def Declaration.namesFunctionUnder (r : ReplacementPolicy) (d : Declaration) : List EntityId :=
  d.namesFunction ++ (if r.any then d.namesFunctionAfterReplacement else [])

/-- Whether a declaration is a friend declaration. -/
def Declaration.isFriendDeclaration (d : Declaration) : Bool :=
  match d.category with
  | .friend _ _ => true
  | _ => false

/-- [module.global.frag]/2, first four bullets: `D` is directly named by `S`:
`D` does not declare a function or function template and `S` names it; or `D`
declares a function or function template named by an expression of `S`; or
`D` is found by lookup for a dependent call of `S`; or `S` takes the address
of an overload set containing `D` with a dependent target type. -/
def Declaration.namesDecl (r : ReplacementPolicy) (S D : Declaration) : Bool :=
  match D.declaresEntity with
  | none => false
  | some e =>
      (!D.isFunctionOrTemplate && (S.namesUnder r).contains e) ||
      (D.isFunctionOrTemplate && (S.namesFunctionUnder r).contains e) ||
      S.dependentCallTargets.contains e || S.addressOfOverloadSet.contains e

/-- [module.global.frag]/2, last bullet: the conditions under which `D` and
`M` are related: they declare the same entity and `D` is neither a friend
declaration nor in a block scope; `D` declares a namespace `N` and `M` is a
member of `N`; one declares a class or class template `C` and the other a
member or friend of `C`; one declares an enumeration `E` and the other an
enumerator of `E`; `D` declares a function or variable and `M` is declared in
`D`; one declares a template and the other a specialization or instantiation
of it; `M` declares a class template and `D` is a deduction guide for it;
one declares a class or enumeration type and the other introduces a typedef
name for linkage purposes for that type. -/
def Declaration.relatedThrough (D M : Declaration) : Bool :=
  (D.declaresEntity.isSome && D.declaresEntity == M.declaresEntity &&
    !D.isFriendDeclaration && !D.inBlockScope) ||
  (D.namespaceName.isSome && M.memberOfNamespace == D.namespaceName) ||
  (D.declaresClass.isSome && D.declaresClass == M.memberOrFriendOf) ||
  (M.declaresClass.isSome && M.declaresClass == D.memberOrFriendOf) ||
  (D.declaresEnum.isSome && D.declaresEnum == M.enumeratorOf) ||
  (M.declaresEnum.isSome && M.declaresEnum == D.enumeratorOf) ||
  (D.isFunctionOrVariable && M.declaredWithin == some D.id) ||
  (D.declaresTemplate.isSome && D.declaresTemplate == M.specializesOrInstantiates) ||
  (M.declaresTemplate.isSome && M.declaresTemplate == D.specializesOrInstantiates) ||
  (M.declaresTemplate.isSome && D.guideFor == M.declaresTemplate) ||
  (D.typedefFor.isSome && (D.typedefFor == M.declaresClass || D.typedefFor == M.declaresEnum)) ||
  (M.typedefFor.isSome && (M.typedefFor == D.declaresClass || M.typedefFor == D.declaresEnum))

/-- [module.global.frag]/2 on positions: `l` is decl-reachable from `k` in
the declaration list `ds`, inductively; only positions of `ds` are related. -/
inductive DeclReachableIdx (r : ReplacementPolicy) (ds : List Declaration) : Nat → Nat → Prop where
  /-- The declaration at `l` is named by the declaration at `k`. -/
  | named (k l : Nat) (hk : k < ds.length) (hl : l < ds.length)
    (h : ds[k]!.namesDecl r ds[l]! = true) : DeclReachableIdx r ds k l
  /-- Through a declaration at `m`, not a namespace-definition, decl-reachable
  from `k`, that names `l`. -/
  | throughNamed (k m l : Nat) (hM : DeclReachableIdx r ds k m)
    (hns : ds[m]!.isNamespaceDefinition = false) (hl : l < ds.length)
    (h : ds[m]!.namesDecl r ds[l]! = true) : DeclReachableIdx r ds k l
  /-- Through a declaration at `m`, not a namespace-definition, decl-reachable
  from `k`, related to `l`. -/
  | throughRelated (k m l : Nat) (hM : DeclReachableIdx r ds k m)
    (hns : ds[m]!.isNamespaceDefinition = false) (hl : l < ds.length)
    (h : ds[l]!.relatedThrough ds[m]! = true) : DeclReachableIdx r ds k l

/-- [module.global.frag]/2: `D` is decl-reachable from `S` among the
declarations `ds` of their translation unit. -/
def DeclReachable (r : ReplacementPolicy) (ds : List Declaration) (S D : Declaration) : Prop :=
  ∃ k l, ds[k]? = some S ∧ ds[l]? = some D ∧ DeclReachableIdx r ds k l

/-- The first position of a declaration in `ds` holds it. -/
theorem getElem?_idxOf {ds : List Declaration} {S : Declaration} (h : ds.idxOf S < ds.length) :
    ds[ds.idxOf S]? = some S := by
  rw [List.getElem?_eq_getElem h]
  exact congrArg _ (List.getElem_idxOf h)

/-- The declaration at a position extracting it is `ds[k]!`. -/
theorem getElem!_eq_of_getElem? {ds : List Declaration} {k : Nat} {S : Declaration}
    (hk : ds[k]? = some S) : ds[k]! = S := by
  rw [List.getElem!_eq_getElem?_getD, hk, Option.getD_some]

/-- Both positions of a derivation are positions of `ds`. -/
theorem DeclReachableIdx.lts {r : ReplacementPolicy} {ds : List Declaration} {k l : Nat}
    (h : DeclReachableIdx r ds k l) : k < ds.length ∧ l < ds.length := by
  induction h with
  | named l hk hl _ => exact ⟨hk, hl⟩
  | throughNamed m l hM hns hl _ ih => exact ⟨ih.1, hl⟩
  | throughRelated m l hM hns hl _ ih => exact ⟨ih.1, hl⟩

/-- Reachability on positions depends only on the declaration at the source
position. -/
theorem DeclReachableIdx.congrLeft {r : ReplacementPolicy} {ds : List Declaration} {k k' m : Nat}
    (h : DeclReachableIdx r ds k m) (hk : ds[k]! = ds[k']!) (hk' : k' < ds.length) :
    DeclReachableIdx r ds k' m := by
  induction h with
  | named l hk₀ hl hn =>
    rw [hk] at hn; exact DeclReachableIdx.named _ _ hk' hl hn
  | throughNamed m l hM hns hl h ih =>
    exact DeclReachableIdx.throughNamed _ _ _ ih hns hl h
  | throughRelated m l hM hns hl h ih =>
    exact DeclReachableIdx.throughRelated _ _ _ ih hns hl h

/-- Reachability on positions depends only on the declaration at the target
position. -/
theorem DeclReachableIdx.congrRight {r : ReplacementPolicy} {ds : List Declaration} {k l l' : Nat}
    (h : DeclReachableIdx r ds k l) (hl : ds[l]! = ds[l']!) (hl' : l' < ds.length) :
    DeclReachableIdx r ds k l' := by
  induction h with
  | named l hk₀ hl₀ hn => rw [hl] at hn; exact DeclReachableIdx.named _ _ hk₀ hl' hn
  | throughNamed m l hM hns hl₀ h ih =>
    rw [hl] at h; exact DeclReachableIdx.throughNamed _ _ _ hM hns hl' h
  | throughRelated m l hM hns hl₀ h ih =>
    rw [hl] at h; exact DeclReachableIdx.throughRelated _ _ _ hM hns hl' h

/-- Reachability is transitive through declarations that are not
namespace-definitions. -/
theorem DeclReachableIdx.trans {r : ReplacementPolicy} {ds : List Declaration} {m l : Nat}
    (h2 : DeclReachableIdx r ds m l) {k : Nat} (hk : DeclReachableIdx r ds k m)
    (hns : ds[m]!.isNamespaceDefinition = false) : DeclReachableIdx r ds k l := by
  induction h2 with
  | named l _ hl h => exact DeclReachableIdx.throughNamed _ _ _ hk hns hl h
  | throughNamed m' l hM hns' hl h ih =>
    exact DeclReachableIdx.throughNamed _ _ _ ih hns' hl h
  | throughRelated m' l hM hns' hl h ih =>
    exact DeclReachableIdx.throughRelated _ _ _ ih hns' hl h

/-- [module.global.frag]/2, first bullets: a declaration named by `S` is
decl-reachable from `S`. -/
theorem DeclReachable.named {r : ReplacementPolicy} {ds : List Declaration} {S D : Declaration}
    (hS : ds.idxOf S < ds.length) (hD : ds.idxOf D < ds.length)
    (h : S.namesDecl r D = true) : DeclReachable r ds S D := by
  refine ⟨ds.idxOf S, ds.idxOf D, getElem?_idxOf hS, getElem?_idxOf hD, ?_⟩
  have h' : ds[ds.idxOf S]!.namesDecl r ds[ds.idxOf D]! = true := by
    rw [getElem!_eq_of_getElem? (getElem?_idxOf hS), getElem!_eq_of_getElem? (getElem?_idxOf hD)]
    exact h
  exact DeclReachableIdx.named _ _ hS hD h'

/-- [module.global.frag]/2, last bullet: reachability through a declaration. -/
theorem DeclReachable.through {r : ReplacementPolicy} {ds : List Declaration} {S M D : Declaration}
    (hS : ds.idxOf S < ds.length) (hM : ds.idxOf M < ds.length)
    (hD : ds.idxOf D < ds.length) (hm : DeclReachable r ds S M)
    (hns : M.isNamespaceDefinition = false)
    (h : DeclReachable r ds M D ∨ D.relatedThrough M = true) : DeclReachable r ds S D := by
  have hS' := getElem?_idxOf hS
  have hM' := getElem?_idxOf hM
  have hD' := getElem?_idxOf hD
  have hns' : ds[ds.idxOf M]!.isNamespaceDefinition = false := by
    rw [getElem!_eq_of_getElem? hM']; exact hns
  obtain ⟨k, m, hk, hm', hidx⟩ := hm
  have hidx' : DeclReachableIdx r ds (ds.idxOf S) (ds.idxOf M) :=
    (hidx.congrLeft (getElem!_eq_of_getElem? hk |>.trans (getElem!_eq_of_getElem? hS').symm) hS).congrRight
      (getElem!_eq_of_getElem? hm' |>.trans (getElem!_eq_of_getElem? hM').symm) hM
  refine ⟨ds.idxOf S, ds.idxOf D, hS', hD', ?_⟩
  rcases h with h | h
  · obtain ⟨k', l', hk', hl', hidx''⟩ := h
    have hmid : DeclReachableIdx r ds (ds.idxOf M) l' :=
      hidx''.congrLeft (getElem!_eq_of_getElem? hk' |>.trans (getElem!_eq_of_getElem? hM').symm) hM
    have hlast : DeclReachableIdx r ds (ds.idxOf M) (ds.idxOf D) :=
      hmid.congrRight (getElem!_eq_of_getElem? hl' |>.trans (getElem!_eq_of_getElem? hD').symm) hD
    exact hlast.trans hidx' hns'
  · have hrel : ds[ds.idxOf D]!.relatedThrough ds[ds.idxOf M]! = true := by
      rw [getElem!_eq_of_getElem? hD', getElem!_eq_of_getElem? hM']; exact h
    exact DeclReachableIdx.throughRelated _ _ _ hidx' hns' hD hrel

/-! ## A computable closure -/

/-- The positions in `ds` of the declarations satisfying `f`. -/
def indicesDecls (ds : List Declaration) (f : Declaration → Bool) : List Nat :=
  (List.range ds.length).filter (fun k => (ds[k]?.any f) == true)

theorem mem_indicesDecls (ds : List Declaration) (f : Declaration → Bool) (k : Nat) :
    k ∈ indicesDecls ds f ↔ k < ds.length ∧ ∃ d, ds[k]? = some d ∧ f d = true := by
  unfold indicesDecls
  rw [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hk, hf⟩
    refine ⟨hk, ?_⟩
    cases h : ds[k]? with
    | none => rw [h] at hf; exact absurd hf (by simp)
    | some d => rw [h] at hf; exact ⟨d, rfl, by simpa using hf⟩
  · rintro ⟨hk, d, hd, hf⟩
    exact ⟨hk, by rw [hd]; simpa using hf⟩

theorem indicesDecls_nodup (ds : List Declaration) (f : Declaration → Bool) :
    (indicesDecls ds f).Nodup := (List.nodup_range (n := ds.length)).filter _

theorem indicesDecls_subset (ds : List Declaration) (f : Declaration → Bool) :
    indicesDecls ds f ⊆ List.range ds.length :=
  fun k hk => List.mem_range.mpr ((mem_indicesDecls ds f k).mp hk).1

/-- Membership in `indicesDecls` from a witness. -/
theorem mem_indicesDecls.mpr' (ds : List Declaration) (f : Declaration → Bool) {k : Nat}
    (hk : k < ds.length) (hf : f ds[k]! = true) : k ∈ indicesDecls ds f := by
  rw [mem_indicesDecls]
  have hke : ds[k]! = ds[k] := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  refine ⟨hk, ds[k]!, (List.getElem?_eq_getElem hk).trans (congrArg some hke.symm), hf⟩

/-- The positions of the declarations named by the declaration at `k`. -/
def declStart (r : ReplacementPolicy) (ds : List Declaration) (k : Nat) : List Nat :=
  indicesDecls ds (ds[k]!.namesDecl r ·)

/-- The positions of the declarations made decl-reachable in one step by the
declaration at `k`: none if it is a namespace-definition, otherwise those it
names together with those related to it. -/
def declNext (r : ReplacementPolicy) (ds : List Declaration) (k : Nat) : List Nat :=
  if ds[k]!.isNamespaceDefinition then []
  else indicesDecls ds (fun D => ds[k]!.namesDecl r D || D.relatedThrough ds[k]!)

/-- The positions of the declarations decl-reachable from the declaration at
`k`: the closure of `declNext` from the positions it names. -/
def declClosure (r : ReplacementPolicy) (ds : List Declaration) (k : Nat) : List Nat :=
  reach (declNext r ds) ds.length (declStart r ds k)

/-- `d` is decl-reachable from `s` among `ds`, computed. -/
def declReachableB (r : ReplacementPolicy) (ds : List Declaration) (s d : Declaration) : Bool :=
  (declClosure r ds (ds.idxOf s)).any (fun k => ds[k]? == some d)

theorem declStart_subset (r : ReplacementPolicy) (ds : List Declaration) (k : Nat) :
    declStart r ds k ⊆ List.range ds.length := indicesDecls_subset _ _

theorem declNext_subset (r : ReplacementPolicy) (ds : List Declaration) (k : Nat) :
    declNext r ds k ⊆ List.range ds.length := by
  unfold declNext
  split
  · exact fun _ h => absurd h (by simp)
  · exact indicesDecls_subset _ _

theorem declStart_nodup (r : ReplacementPolicy) (ds : List Declaration) (k : Nat) :
    (declStart r ds k).Nodup := indicesDecls_nodup _ _

theorem declClosure_nodup (r : ReplacementPolicy) (ds : List Declaration) (k : Nat) :
    (declClosure r ds k).Nodup :=
  reach_nodup _ _ (declStart_nodup r ds k)

theorem declClosure_subset (r : ReplacementPolicy) (ds : List Declaration) (k : Nat) :
    declClosure r ds k ⊆ List.range ds.length :=
  reach_subset_nodes _ _ _ (declStart_subset r ds k) (fun x _ => declNext_subset r ds x)

/-- The computed closure is closed under the one-step relation. -/
theorem declClosure_closed (r : ReplacementPolicy) (ds : List Declaration) (k : Nat) :
    Closed (declNext r ds) (declClosure r ds k) := by
  unfold declClosure
  have h := reach_closed _ (List.range ds.length) _ (declStart_subset r ds k)
    (fun x _ => declNext_subset r ds x) (declStart_nodup r ds k)
  rw [List.length_range] at h
  exact h

/-- A declaration named by a non-namespace definition is among its
successors. -/
theorem mem_declNext_of_start {r : ReplacementPolicy} {ds : List Declaration} {k x : Nat}
    (hns : ds[k]!.isNamespaceDefinition = false) (hx : x ∈ declStart r ds k) : x ∈ declNext r ds k := by
  have hx' := (mem_indicesDecls ds _ x).mp hx
  obtain ⟨D, hD, hn⟩ := hx'.2
  rw [← getElem!_eq_of_getElem? hD] at hn
  unfold declNext
  rw [hns]
  refine mem_indicesDecls.mpr' ds _ hx'.1 ?_
  exact Bool.or_eq_true_iff.mpr (Or.inl hn)

/-- The computed closure is exactly the inductive relation on positions. -/
theorem declClosure_iff (r : ReplacementPolicy) (ds : List Declaration) {k l : Nat}
    (hk : k < ds.length) (hl : l < ds.length) :
    l ∈ declClosure r ds k ↔ DeclReachableIdx r ds k l := by
  have h := mem_reach_iff (declNext r ds) (List.range ds.length) (declStart r ds k)
    (declStart_subset r ds k) (fun x _ => declNext_subset r ds x) (declStart_nodup r ds k) l
  rw [List.length_range] at h
  have hklt : ∀ x, x ∈ declClosure r ds k → x < ds.length :=
    fun x hx => List.mem_range.mp (declClosure_subset r ds k hx)
  constructor
  · intro hmem
    have hr : Reachable (declNext r ds) (declStart r ds k) l := h.mp hmem
    clear h hl hmem
    induction hr with
    | start x hx =>
      have hx' := (mem_indicesDecls ds _ x).mp hx
      obtain ⟨D, hD, hn⟩ := hx'.2
      rw [← getElem!_eq_of_getElem? hD] at hn
      exact DeclReachableIdx.named k x hk hx'.1 hn
    | @step y x hy hx ih =>
      have hns : ds[y]!.isNamespaceDefinition = false := by
        cases hn : ds[y]!.isNamespaceDefinition with
        | true =>
          unfold declNext at hx
          rw [hn] at hx
          simp at hx
        | false => rfl
      unfold declNext at hx
      rw [hns] at hx
      have hx' := (mem_indicesDecls ds _ x).mp hx
      obtain ⟨D, hD, hn⟩ := hx'.2
      rw [← getElem!_eq_of_getElem? hD] at hn
      rcases Bool.or_eq_true_iff.mp hn with hn | hn
      · exact DeclReachableIdx.throughNamed k y x ih hns hx'.1 hn
      · exact DeclReachableIdx.throughRelated k y x ih hns hx'.1 hn
  · intro hidx
    have hiff : ∀ x, x ∈ declClosure r ds k ↔ Reachable (declNext r ds) (declStart r ds k) x := by
      intro x
      unfold declClosure
      rw [← List.length_range (n := ds.length)]
      exact mem_reach_iff _ _ _ (declStart_subset r ds k)
        (fun y _ => declNext_subset r ds y) (declStart_nodup r ds k) x
    clear h
    induction hidx with
    | named l hk hl hn =>
      exact (hiff l).mpr (Reachable.start l (mem_indicesDecls.mpr' ds _ hl hn))
    | throughNamed m l hM hns hl h ihM =>
      have hm : m < ds.length := hM.lts.2
      have him : m ∈ declClosure r ds k := ihM hm
      refine (hiff l).mpr (Reachable.step ((hiff m).mp him) ?_)
      exact mem_declNext_of_start hns (mem_indicesDecls.mpr' ds _ hl h)
    | throughRelated m l hM hns hl h ihM =>
      have hm : m < ds.length := hM.lts.2
      have him : m ∈ declClosure r ds k := ihM hm
      refine (hiff l).mpr (Reachable.step ((hiff m).mp him) ?_)
      unfold declNext
      rw [hns]
      exact mem_indicesDecls.mpr' ds _ hl (Bool.or_eq_true_iff.mpr (Or.inr h))

/-- The closure from a position depends only on the declaration there. -/
theorem declClosure_congr (r : ReplacementPolicy) (ds : List Declaration) {k k' : Nat}
    (h : ds[k]? = ds[k']?) : declClosure r ds k = declClosure r ds k' := by
  have h' : ds[k]! = ds[k']! := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, h]
  unfold declClosure declStart declNext
  rw [h']

/-- The computed predicate decides decl-reachability among the declarations
of `ds`, provided source and target are in `ds`. -/
theorem declReachableB_iff (r : ReplacementPolicy) (ds : List Declaration) (S D : Declaration)
    (hS : ds.idxOf S < ds.length) (hD : ds.idxOf D < ds.length) :
    declReachableB r ds S D = true ↔ DeclReachable r ds S D := by
  unfold declReachableB DeclReachable
  have hS' := getElem?_idxOf hS
  have hD' := getElem?_idxOf hD
  constructor
  · intro hb
    rcases List.any_eq_true.mp hb with ⟨l, hl, hbeq⟩
    have hl' : ds[l]? = some D := beq_iff_eq.mp hbeq
    have hlt := List.mem_range.mp (declClosure_subset r ds _ hl)
    exact ⟨ds.idxOf S, l, hS', hl', (declClosure_iff r ds hS hlt).mp hl⟩
  · rintro ⟨k, l, hk, hl, hidx⟩
    refine List.any_eq_true.mpr ⟨l, ?_, beq_iff_eq.mpr hl⟩
    have hmem : l ∈ declClosure r ds k :=
      (declClosure_iff r ds (List.getElem?_eq_some_iff.mp hk).1 (List.getElem?_eq_some_iff.mp hl).1).mpr hidx
    rw [declClosure_congr r ds (hk.trans hS'.symm)] at hmem
    exact hmem

/-! ## [module.global.frag]/3: discarded declarations -/

/-- The declarations of the `declaration-seq` of a translation unit: the
purview declarations and those of the private-module-fragment. -/
def TranslationUnit.declarationSeq (u : TranslationUnit) : List Declaration :=
  u.decls ++ (u.priv.getD [])

/-- [module.global.frag]/3: a declaration `D` in the global module fragment of
a module unit is discarded if it is not decl-reachable from any declaration in
the `declaration-seq` of the translation unit. -/
def Declaration.discarded (r : ReplacementPolicy) (u : TranslationUnit) (D : Declaration) : Prop :=
  D ∈ u.gmfDeclarations ∧
    ∀ S ∈ u.declarationSeq, ¬ DeclReachable r (u.allDeclarations) S D

/-- The same, computed. -/
def Declaration.discardedB (r : ReplacementPolicy) (u : TranslationUnit) (D : Declaration) : Bool :=
  (u.gmfDeclarations.contains D) &&
    !(u.declarationSeq).any (fun S => declReachableB r (u.allDeclarations) S D)

/-- The `declaration-seq` is part of the declarations of the unit. -/
theorem TranslationUnit.declarationSeq_subset (u : TranslationUnit) :
    u.declarationSeq ⊆ u.allDeclarations := by
  intro x hx
  change x ∈ ((u.gmf.getD []) ++ u.decls) ++ u.priv.getD []
  rw [List.append_assoc]
  exact List.mem_append.mpr (Or.inr hx)

/-- The declarations of the global module fragment are among all declarations. -/
theorem TranslationUnit.gmfDeclarations_mem (u : TranslationUnit) {D : Declaration}
    (h : D ∈ u.gmfDeclarations) : D ∈ u.allDeclarations := by
  change D ∈ ((u.gmf.getD []) ++ u.decls) ++ u.priv.getD []
  exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h)))

/-- The propositional and computed notions of a discarded declaration agree. -/
theorem Declaration.discarded_iff (r : ReplacementPolicy) (u : TranslationUnit) (D : Declaration) :
    D.discarded r u ↔ D.discardedB r u = true := by
  have hD : ∀ {D : Declaration}, D ∈ u.gmfDeclarations →
      u.allDeclarations.idxOf D < u.allDeclarations.length := by
    intro D h
    exact List.idxOf_lt_length_iff.mpr (u.gmfDeclarations_mem h)
  constructor
  · rintro ⟨h1, h2⟩
    simp only [discardedB, Bool.and_eq_true_iff, List.contains_iff_mem, Bool.not_eq_true']
    refine ⟨h1, Bool.eq_false_iff.mpr ?_⟩
    intro hany
    rcases List.any_eq_true.mp hany with ⟨S, hS, hb⟩
    exact h2 S hS ((declReachableB_iff r u.allDeclarations S D
      (List.idxOf_lt_length_iff.mpr (u.declarationSeq_subset hS)) (hD h1)).mp (of_decide_eq_true hb))
  · intro h
    rw [discardedB, Bool.and_eq_true_iff, List.contains_iff_mem, Bool.not_eq_true'] at h
    refine ⟨h.1, ?_⟩
    intro S hS hreach
    have hb : (fun S => declReachableB r u.allDeclarations S D) S = true :=
      (declReachableB_iff r u.allDeclarations S D
        (List.idxOf_lt_length_iff.mpr (u.declarationSeq_subset hS)) (hD h.1)).mpr hreach
    have hb := (List.any_eq_true (l := u.declarationSeq) (p := fun S => declReachableB r u.allDeclarations S D)).mpr ⟨S, hS, hb⟩
    rw [h.2] at hb
    exact absurd hb (by simp)

instance (r : ReplacementPolicy) (u : TranslationUnit) (D : Declaration) :
    Decidable (D.discarded r u) := decidable_of_iff _ (D.discarded_iff r u).symm

/-- The declarations discarded from the global module fragment of `u`. -/
def TranslationUnit.discardedDeclarations (r : ReplacementPolicy) (u : TranslationUnit) :
    List Declaration :=
  u.gmfDeclarations.filter (Declaration.discardedB r u)

/-- [module.global.frag]/3 note: a discarded declaration is neither reachable
nor visible to name lookup outside the module unit; see [module.reach]. -/
theorem Declaration.discarded_not_reachable {r : ReplacementPolicy} {u : TranslationUnit}
    {D : Declaration} (h : D.discarded r u) {S : Declaration}
    (hS : S ∈ u.declarationSeq) : ¬ DeclReachable r (u.allDeclarations) S D :=
  h.2 S hS

/-! ## [module.global.frag]/4: examples -/

namespace GlobalFragExample

/-- `const int size = 2;` -/
def size : Declaration :=
  { id := 1, declaresEntity := some { id := 1 }, isFunctionOrVariable := true, isDefinition := true }

/-- `int ary1[size];` names `size` in a constant expression; whether `size`
is decl-reachable from `ary1` is unspecified ([module.global.frag]/4). -/
def ary1 : Declaration :=
  { id := 2, declaresEntity := some { id := 2 }, isFunctionOrVariable := true, namesAfterReplacement := [{ id := 1 }] }

/-- `constexpr int identity(int x) { return x; }` -/
def identity : Declaration :=
  { id := 3, declaresEntity := some { id := 3 }, isFunctionOrTemplate := true, isDefinition := true }

/-- `int ary2[identity(2)];` -/
def ary2 : Declaration :=
  { id := 4, declaresEntity := some { id := 4 }, isFunctionOrVariable := true,
    namesFunctionAfterReplacement := [{ id := 3 }] }

/-- The policy performing every replacement. -/
def allReplaced : ReplacementPolicy :=
  { replaceAliases := true, replaceAliasTemplates := true, replaceDecltype := true,
    evaluateConstants := true, replaceSplices := true }

-- Without constant evaluation `size` and `identity` are not decl-reachable ...
#guard !declReachableB {} [size, ary1, identity, ary2] ary1 size
#guard !declReachableB {} [size, ary1, identity, ary2] ary2 identity
-- ... and with it they are.
#guard declReachableB allReplaced [size, ary1, identity, ary2] ary1 size
#guard declReachableB allReplaced [size, ary1, identity, ary2] ary2 identity

/-- `namespace N { struct X {}; int d(); int e(); inline int f(X, int = d()) { return e(); }
int g(X); int h(X); }` of `foo.h`, included by the global module fragment of `M`. -/
def n : Declaration :=
  { id := 10, declaresEntity := some { id := 10 }, category := .namespace (some "N") .external }

/-- `struct X {};` -/
def x : Declaration :=
  { id := 11, declaresEntity := some { id := 11 }, declaresClass := some { id := 11 }, memberOfNamespace := some "N" }

/-- `int d();` -/
def d : Declaration :=
  { id := 12, declaresEntity := some { id := 12 }, isFunctionOrTemplate := true, memberOfNamespace := some "N" }

/-- `int e();` -/
def e : Declaration :=
  { id := 13, declaresEntity := some { id := 13 }, isFunctionOrTemplate := true, memberOfNamespace := some "N" }

/-- `inline int f(X, int = d()) { return e(); }`: names `X`, `d` (default argument) and `e`. -/
def f : Declaration :=
  { id := 14, declaresEntity := some { id := 14 }, isFunctionOrTemplate := true, isDefinition := true,
    memberOfNamespace := some "N", names := [{ id := 11 }], namesFunction := [{ id := 12 }, { id := 13 }] }

/-- `int g(X);` -/
def g : Declaration :=
  { id := 15, declaresEntity := some { id := 15 }, isFunctionOrTemplate := true, memberOfNamespace := some "N" }

/-- `int h(X);` -/
def h : Declaration :=
  { id := 16, declaresEntity := some { id := 16 }, isFunctionOrTemplate := true, memberOfNamespace := some "N" }

/-- `template<typename T> int use_f() { N::X x; return f(x, 123); }` -/
def useF : Declaration :=
  { id := 20, declaresEntity := some { id := 20 }, isFunctionOrTemplate := true,
    names := [{ id := 11 }, { id := 10 }], namesFunction := [{ id := 14 }] }

/-- `template<typename T> int use_g() { N::X x; return g((T(), x)); }`: `g` is
found only by the dependent lookup performed for the instantiation
`use_g<int>`, not from `use_g` itself. -/
def useG : Declaration :=
  { id := 21, declaresEntity := some { id := 21 }, isFunctionOrTemplate := true,
    names := [{ id := 11 }, { id := 10 }] }

/-- The instantiation `use_g<int>`, whose dependent call names `g`. -/
def useGInt : Declaration :=
  { id := 22, declaresEntity := some { id := 22 }, isFunctionOrTemplate := true,
    specializesOrInstantiates := some { id := 21 }, namesFunction := [{ id := 15 }] }

/-- `template<typename T> int use_h() { N::X x; return h((T(), x)); }` -/
def useH : Declaration :=
  { id := 24, declaresEntity := some { id := 24 }, isFunctionOrTemplate := true,
    names := [{ id := 11 }, { id := 10 }] }

/-- The instantiation `use_h<int>`, whose dependent call names `h`. -/
def useHInt : Declaration :=
  { id := 25, declaresEntity := some { id := 25 }, isFunctionOrTemplate := true,
    specializesOrInstantiates := some { id := 24 }, namesFunction := [{ id := 16 }] }

/-- `int k = use_h<int>();` names the instantiation by an expression. -/
def k : Declaration :=
  { id := 23, declaresEntity := some { id := 23 }, isFunctionOrVariable := true, namesFunction := [{ id := 25 }] }

/-- The declarations of the purview of the module interface unit of `M`, after
the declarations of `foo.h` in its global module fragment. -/
def decls : List Declaration := [n, x, d, e, f, g, h, useF, useG, useGInt, useH, useHInt, k]

-- `N::X` and `N` are named by `use_f`, and so is `N::f`.
#guard declReachableB {} decls useF x
#guard declReachableB {} decls useF n
#guard declReachableB {} decls useF f
-- `N::e` is indirectly decl-reachable from `use_f` (through `N::f`), and so is `N::d`.
#guard declReachableB {} decls useF e
#guard declReachableB {} decls useF d
-- `N::g` is not decl-reachable from `use_g` ...
#guard !declReachableB {} decls useG g
-- ... but it is from the instantiation `use_g<int>`, which nothing names.
#guard declReachableB {} decls useGInt g
#guard !declReachableB {} decls k g
-- `N::h` is not decl-reachable from `use_h`, but from `use_h<int>` and so from `k`.
#guard !declReachableB {} decls useH h
#guard declReachableB {} decls useHInt h
#guard declReachableB {} decls k h

/-- The module interface unit of `M`. -/
def interface : TranslationUnit :=
  { id := 1, moduleDecl := some { hasExport := true, name := { ident := "M" } },
    gmf := some [n, x, d, e, f, g, h], decls := [useF, useG, useH, useHInt, k] }

-- `N::g` is discarded: it is not decl-reachable from the purview of `M`.
#guard interface.discardedDeclarations {} == [g]
-- Without the instantiation `use_h<int>`, `N::h` is discarded too.
#guard ({ interface with decls := [useF, useG, useH] } : TranslationUnit).discardedDeclarations {} ==
  [g, h]
-- In a module unit without purview declarations, everything is discarded.
#guard ({ interface with decls := [] } : TranslationUnit).discardedDeclarations {} ==
  [n, x, d, e, f, g, h]
-- The global module fragment requires a module-declaration.
#guard !decide ({ interface with moduleDecl := none } : TranslationUnit).globalFragmentRequirement.holds
#guard decide (interface.globalFragmentRequirement.holds)

end GlobalFragExample

end CppStd.Modules.Part01

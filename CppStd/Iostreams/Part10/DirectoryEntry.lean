import CppStd.Iostreams.Part10.FileSystem

/-!
# [fs.class.directory.entry] Class `directory_entry`
-/

namespace CppStd.Iostreams.Part10

/-! ## [fs.class.directory.entry.general] General -/

/-- A `directory_entry` object ([fs.class.directory.entry.general]/1): stores a
`path` object and may store additional objects for file attributes. -/
structure DirectoryEntry where
  /-- \exposid{path-object} (the synopsis' private member). -/
  pathObject : Path := {}
  /-- The stored ("cached") file attributes. -/
  cache : Cache := {}
  deriving Repr, DecidableEq, Inhabited

/-- [fs.class.directory.entry.general]/2: a stored attribute value is
*cached*. -/
def DirectoryEntry.isCached (d : DirectoryEntry) (k : AttrKind) : Bool := d.cache.has k

/-- [fs.class.directory.entry.general]/3 note: an iterator may fill the cache
directly. -/
def DirectoryEntry.withCache (d : DirectoryEntry) (c : Cache) : DirectoryEntry := { d with cache := c }

namespace DirectoryEntry

/-- `directory_entry() noexcept = default`: `path() == path()`, nothing cached. -/
def defaultEntry : DirectoryEntry := {}

/-- [fs.dir.entry.obs] `path()` and `operator const filesystem::path&()`: the
path object. -/
def path (d : DirectoryEntry) : Path := d.pathObject

/-- The synopsis' `operator==` ([fs.dir.entry.obs]): compares the path objects. -/
def beq (a b : DirectoryEntry) : Bool := a.pathObject == b.pathObject

/-- `operator==` compares the path objects only ([fs.dir.entry.obs]). -/
instance : BEq DirectoryEntry := ⟨DirectoryEntry.beq⟩

/-- Unfold `==` to `beq`. -/
theorem beq_eq (a b : DirectoryEntry) : (a == b) = (a.pathObject == b.pathObject) := rfl

/-- `==` is decidable equality of the path objects. -/
theorem beq_eq_decide (a b : DirectoryEntry) : (a == b) = decide (a.pathObject = b.pathObject) := rfl

/-- `lhs == rhs` exactly when `lhs.path_object() == rhs.path_object()`
([fs.dir.entry.obs]). -/
theorem beq_iff (a b : DirectoryEntry) : (a == b) = true ↔ a.pathObject = b.pathObject := by
  rw [beq_eq_decide, decide_eq_true_eq]

/-- Equality of entries ignores the cached attributes: two entries for the
same path compare equal however they were cached. -/
theorem beq_of_cache (d : DirectoryEntry) (c : Cache) : (d == d.withCache c) = true := by
  rw [beq_iff]; rfl

end DirectoryEntry

/-! ## Cached attributes and the file system queries -/

/-- `Cache.store`: record the value `v` of the attribute `k`. -/
def Cache.store (c : Cache) : AttrKind → AttrValue → Cache
  | .fileSize, .uintmax n => { c with fileSize := some n }
  | .hardLinkCount, .uintmax n => { c with hardLinkCount := some n }
  | .lastWriteTime, .time t => { c with lastWriteTime := some t }
  | .status, .status s => { c with status := some s }
  | .symlinkStatus, .status s => { c with symlinkStatus := some s }
  | _, _ => c

/-- Storing a value leaves the other attributes as they were. -/
theorem Cache.store_has (c : Cache) (k : AttrKind) (v : AttrValue) (j : AttrKind) :
    c.has j = true → (c.store k v).has j = true := by
  cases k <;> cases v <;> cases j <;> simp [Cache.store, Cache.has, Cache.get]

/-- `status()`: If cached, the status attribute value; otherwise `status(path())`
(the `error_code` overload's value, [fs.dir.entry.obs]). -/
def DirectoryEntry.statusQuery (k : Ctx) (d : DirectoryEntry) : EcResult FileStatus :=
  match d.cache.status with
  | some s => Except.ok s
  | none => k.status d.pathObject

/-- `symlink_status()`: If cached, the symlink status attribute value;
otherwise `symlink_status(path())`. -/
def DirectoryEntry.symlinkStatusQuery (k : Ctx) (d : DirectoryEntry) : EcResult FileStatus :=
  match d.cache.symlinkStatus with
  | some s => Except.ok s
  | none => k.symlinkStatus d.pathObject

/-- The observer of attribute `kind` (`error_code` overload): the cached value
if there is one, otherwise the file system query for `path()`
([fs.dir.entry.obs]). -/
def DirectoryEntry.query (k : Ctx) (d : DirectoryEntry) : AttrKind → EcResult AttrValue
  | .fileSize => match d.cache.fileSize with
    | some n => Except.ok (.uintmax n)
    | none => k.fileSize d.pathObject |>.map AttrValue.uintmax
  | .hardLinkCount => match d.cache.hardLinkCount with
    | some n => Except.ok (.uintmax n)
    | none => k.hardLinkCount d.pathObject |>.map AttrValue.uintmax
  | .lastWriteTime => match d.cache.lastWriteTime with
    | some t => Except.ok (.time t)
    | none => k.lastWriteTime d.pathObject |>.map AttrValue.time
  | .status => d.statusQuery k |>.map AttrValue.status
  | .symlinkStatus => d.symlinkStatusQuery k |>.map AttrValue.status

/-- [fs.class.directory.entry.general]/2: a cached attribute's observer returns
the cached value without any file system access, so the result does not
depend on the file system the queries would consult. -/
theorem DirectoryEntry.query_cached (k₁ k₂ : Ctx) (d : DirectoryEntry) (kind : AttrKind)
    (v : AttrValue) (h : d.cache.get kind = some v) :
    d.query k₁ kind = Except.ok v ∧ d.query k₂ kind = Except.ok v := by
  match kind, h with
  | .fileSize, h =>
    simp only [Cache.get] at h
    cases hx : d.cache.fileSize with
    | none => rw [hx] at h; simp at h
    | some a =>
      rw [hx] at h; simp only [Option.map_some] at h
      rw [← Option.some.inj h]; simp [DirectoryEntry.query, hx]
  | .hardLinkCount, h =>
    simp only [Cache.get] at h
    cases hx : d.cache.hardLinkCount with
    | none => rw [hx] at h; simp at h
    | some a =>
      rw [hx] at h; simp only [Option.map_some] at h
      rw [← Option.some.inj h]; simp [DirectoryEntry.query, hx]
  | .lastWriteTime, h =>
    simp only [Cache.get] at h
    cases hx : d.cache.lastWriteTime with
    | none => rw [hx] at h; simp at h
    | some a =>
      rw [hx] at h; simp only [Option.map_some] at h
      rw [← Option.some.inj h]; simp [DirectoryEntry.query, hx]
  | .status, h =>
    simp only [Cache.get] at h
    cases hx : d.cache.status with
    | none => rw [hx] at h; simp at h
    | some a =>
      rw [hx] at h; simp only [Option.map_some] at h
      rw [← Option.some.inj h]; simp [DirectoryEntry.query, DirectoryEntry.statusQuery, hx] <;> rfl
  | .symlinkStatus, h =>
    simp only [Cache.get] at h
    cases hx : d.cache.symlinkStatus with
    | none => rw [hx] at h; simp at h
    | some a =>
      rw [hx] at h; simp only [Option.map_some] at h
      rw [← Option.some.inj h]; simp [DirectoryEntry.query, DirectoryEntry.symlinkStatusQuery, hx] <;> rfl

/-- Without a cached value the observer is the file system query for `path()`. -/
theorem DirectoryEntry.query_uncached (k : Ctx) (d : DirectoryEntry) (kind : AttrKind)
    (h : d.cache.get kind = none) : d.query k kind = k.query kind d.pathObject := by
  cases kind <;> simp [DirectoryEntry.query, DirectoryEntry.statusQuery,
    DirectoryEntry.symlinkStatusQuery, Cache.get, Ctx.query] at h ⊢ <;> simp_all

/-! ## `refresh()` ([fs.dir.entry.mods]) -/

/-- The attributes `refresh()` stores: those the implementation caches. -/
def refreshedKinds (k : Ctx) : List AttrKind :=
  [AttrKind.fileSize, .hardLinkCount, .lastWriteTime, .status, .symlinkStatus].filter k.impl.caches

@[simp] theorem refreshedKinds_nodup (k : Ctx) : (refreshedKinds k).Nodup := by
  simp only [refreshedKinds]
  exact List.nodup_filter _ _ (by decide)

/-- The cache holding exactly the value of one attribute, as reported by the
file system query for that attribute (`error_code` overload). -/
def Ctx.queryCache (k : Ctx) : AttrKind → Path → EcResult Cache
  | .fileSize, p => k.fileSize p |>.map (fun n => ({ fileSize := some n } : Cache))
  | .hardLinkCount, p => k.hardLinkCount p |>.map (fun n => ({ hardLinkCount := some n } : Cache))
  | .lastWriteTime, p => k.lastWriteTime p |>.map (fun t => ({ lastWriteTime := some t } : Cache))
  | .status, p => k.status p |>.map (fun s => ({ status := some s } : Cache))
  | .symlinkStatus, p => k.symlinkStatus p |>.map (fun s => ({ symlinkStatus := some s } : Cache))

/-- `queryCache` holds a value for `kind` and nothing else. -/
theorem Ctx.queryCache_ok (k : Ctx) (kind : AttrKind) (p : Path) (v : Cache)
    (h : k.queryCache kind p = Except.ok v) : (∃ a, v.get kind = some a) ∧ ∀ j, j ≠ kind → v.get j = none := by
  cases kind <;>
    simp only [Ctx.queryCache, Except.map] at h <;>
    (split at h <;> simp_all) <;>
    (cases v <;> (obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h) <;>
      simp only [Cache.get] <;> (refine ⟨⟨_, rfl⟩, ?_⟩ <;> intro j hj <;> cases j <;> simp_all))

/-- Mapping commutes with the option union. -/
theorem Option.map_or {α β : Type} (f : α → β) (x y : Option α) :
    (x.or y).map f = (x.map f).or (y.map f) := by cases x <;> cases y <;> simp

/-- `a.merge b`: the cache with `b`'s attributes taking precedence over `a`'s
(the refreshed values win over the stale ones). -/
def Cache.merge (a b : Cache) : Cache :=
  ⟨(b.fileSize).orElse fun _ => a.fileSize, (b.hardLinkCount).orElse fun _ => a.hardLinkCount,
    (b.lastWriteTime).orElse fun _ => a.lastWriteTime, (b.status).orElse fun _ => a.status,
    (b.symlinkStatus).orElse fun _ => a.symlinkStatus⟩

@[simp] theorem Cache.merge_get (a b : Cache) (kind : AttrKind) :
    (a.merge b).get kind = (b.get kind).orElse (fun _ => a.get kind) := by
  cases kind <;> simp [Cache.merge, Cache.get, Option.map_or]

/-- A merged cache has every kind the first operand had. -/
theorem Cache.merge_has_of (a b : Cache) (kind : AttrKind) (h : a.has kind = true) :
    (a.merge b).has kind = true := by
  unfold Cache.has at h ⊢
  rw [Cache.merge_get]
  cases h' : a.get kind with
  | none => rw [h'] at h; simp at h
  | some x => cases h'' : b.get kind with
    | none => rfl
    | some y => rfl

/-- A merged cache has every kind the second (refreshed) operand had. -/
theorem Cache.merge_has_of' (a b : Cache) (kind : AttrKind) (h : b.has kind = true) :
    (a.merge b).has kind = true := by
  unfold Cache.has at h ⊢
  rw [Cache.merge_get]
  cases h' : b.get kind with
  | none => rw [h'] at h; simp at h
  | some x => rfl

/-- Success is `value == 0` ([syserr.errcode]). -/
theorem ErrorCode.is_success_iff (ec : ErrorCode) : ec.isSuccess = true ↔ ec.value = 0 :=
  ErrorCode.is_success_zero ec

/-- A nonzero value is not a success. -/
theorem ErrorCode.not_success_of (ec : ErrorCode) (h : ec.value ≠ 0) : ec.isSuccess = false := by
  cases hb : ec.isSuccess with
  | false => rfl
  | true => exact absurd ((ErrorCode.is_success_iff ec).mp hb) h

/-- A value different from `0` is not a success. -/
theorem ErrorCode.not_success_of_ne (ec : ErrorCode) (h : ¬ ec.value = 0) : ec.isSuccess = false :=
  ErrorCode.not_success_of ec h

/-- An error reported by `nodeOf` is always "permission denied". -/
theorem FileSystem.nodeOf_error (k : Ctx) (p : Path) (ec : ErrorCode)
    (h : k.fs.nodeOf k.impl p = Except.error ec) : ec = k.impl.accessDenied := by
  simp only [FileSystem.nodeOf] at h
  split at h
  · exact (Except.error.inj h).symm
  · exact absurd h (by cases hq : k.fs.resolve k.impl p <;> simp)

/-- An error reported by `nodeOf` is never a success value. -/
theorem FileSystem.nodeOf_error_not_success (k : Ctx) (p : Path) (ec : ErrorCode)
    (h : k.fs.nodeOf k.impl p = Except.error ec) : ec.isSuccess = false := by
  rw [FileSystem.nodeOf_error k p ec h]
  exact ErrorCode.not_success_of _ k.impl.accessDenied_isError

/-- Mapping a value cannot produce an error. -/
theorem Except.map_error_inv {α β : Type} (f : α → β) (x : EcResult α) (ec : ErrorCode)
    (h : Except.map f x = Except.error ec) : x = Except.error ec := by
  cases x with
  | error e => exact congrArg _ (Except.error.inj h)
  | ok a => nomatch h

/-- The queries based on `nodeOf` report an error only with a non-success
error code ([fs.err.report]/3: the `error_code` overload reports through `ec`). -/
theorem Ctx.fileSize_error_not_success (k : Ctx) (p : Path) (ec : ErrorCode)
    (h : k.fileSize p = Except.error ec) : ec.isSuccess = false := by
  simp only [Ctx.fileSize] at h
  split at h
  · rw [← Except.error.inj h]
    exact FileSystem.nodeOf_error_not_success _ _ _ (by assumption)
  · rw [← Except.error.inj h]; exact ErrorCode.not_success_of _ k.impl.noSuchFile_isError
  · simp at h

/-- See `Ctx.fileSize_error_not_success`. -/
theorem Ctx.hardLinkCount_error_not_success (k : Ctx) (p : Path) (ec : ErrorCode)
    (h : k.hardLinkCount p = Except.error ec) : ec.isSuccess = false := by
  simp only [Ctx.hardLinkCount] at h
  split at h
  · rw [← Except.error.inj h]
    exact FileSystem.nodeOf_error_not_success _ _ _ (by assumption)
  · rw [← Except.error.inj h]; exact ErrorCode.not_success_of _ k.impl.noSuchFile_isError
  · simp at h

/-- See `Ctx.fileSize_error_not_success`. -/
theorem Ctx.lastWriteTime_error_not_success (k : Ctx) (p : Path) (ec : ErrorCode)
    (h : k.lastWriteTime p = Except.error ec) : ec.isSuccess = false := by
  simp only [Ctx.lastWriteTime] at h
  split at h
  · rw [← Except.error.inj h]
    exact FileSystem.nodeOf_error_not_success _ _ _ (by assumption)
  · rw [← Except.error.inj h]; exact ErrorCode.not_success_of _ k.impl.noSuchFile_isError
  · simp at h

/-- See `Ctx.fileSize_error_not_success`. -/
theorem Ctx.status_error_not_success (k : Ctx) (p : Path) (ec : ErrorCode)
    (h : k.status p = Except.error ec) : ec.isSuccess = false := by
  simp only [Ctx.status] at h
  split at h
  · rw [← Except.error.inj h]
    exact FileSystem.nodeOf_error_not_success _ _ _ (by assumption)
  · simp at h
  · simp at h

/-- See `Ctx.fileSize_error_not_success`. -/
theorem Ctx.symlinkStatus_error_not_success (k : Ctx) (p : Path) (ec : ErrorCode)
    (h : k.symlinkStatus p = Except.error ec) : ec.isSuccess = false := by
  simp only [Ctx.symlinkStatus] at h
  split at h
  · rw [← Except.error.inj h]; exact ErrorCode.not_success_of _ k.impl.accessDenied_isError
  · split at h <;> simp at h

/-- Every query reports an error only with a non-success error code. -/
theorem Ctx.query_error_not_success (k : Ctx) (kind : AttrKind) (p : Path) (ec : ErrorCode)
    (h : k.queryCache kind p = Except.error ec) : ec.isSuccess = false := by
  cases kind <;> simp only [Ctx.queryCache] at h
  · exact Ctx.fileSize_error_not_success k p ec (Except.map_error_inv _ (k.fileSize p) ec h)
  · exact Ctx.hardLinkCount_error_not_success k p ec (Except.map_error_inv _ (k.hardLinkCount p) ec h)
  · exact Ctx.lastWriteTime_error_not_success k p ec (Except.map_error_inv _ (k.lastWriteTime p) ec h)
  · exact Ctx.status_error_not_success k p ec (Except.map_error_inv _ (k.status p) ec h)
  · exact Ctx.symlinkStatus_error_not_success k p ec (Except.map_error_inv _ (k.symlinkStatus p) ec h)

/-- `refresh()`, iterated over the cached attribute kinds: queries each
attribute and stores the values, stopping at the first error
([fs.class.directory.entry.general]/2). -/
def refreshGo (k : Ctx) (p : Path) : List AttrKind → Cache × ErrorCode → Cache × ErrorCode
  | [], r => r
  | kind :: rest, (c, ec) =>
    if ec.isSuccess then
      match k.queryCache kind p with
      | Except.error ec' => refreshGo k p rest (c, ec')
      | Except.ok v => refreshGo k p rest (c.merge v, ec)
    else (c, ec)

/-- The postcondition of `refreshGo k p kinds (c, ec₀) = (c', ec)`: on success every
attribute in `kinds` is stored with its current value and all other attributes
keep the value `c` had; on failure the reported error is the first one a query
produced (or the incoming one). -/
def RefreshGoPost (k : Ctx) (p : Path) (kinds : List AttrKind) (c : Cache) (ec₀ ec : ErrorCode)
    (c' : Cache) : Prop :=
  ((ec.isSuccess = true ∧
      ∀ kind ∈ kinds, ∃ v a, k.queryCache kind p = Except.ok v ∧ v.get kind = some a ∧
        c'.get kind = some a) ∨
    (ec.isSuccess = false ∧ (ec = ec₀ ∨ ∃ kind ∈ kinds, k.queryCache kind p = Except.error ec))) ∧
  (∀ kind, kind ∉ kinds → c'.get kind = c.get kind) ∧
  (∀ kind, c.has kind = true → c'.has kind = true)

/-- A Boolean that is not `true` is `false` (used throughout the `refresh`
proofs of [fs.dir.entry.mods]). -/
theorem Bool.eq_false_of_ne (b : Bool) (h : ¬ b = true) : b = false := by
  cases h' : b with
  | false => rfl
  | true => exact absurd h' h

/-- Once an error is pending, `refresh()` stores nothing: the pair is
returned unchanged ([fs.class.directory.entry.general]/2). -/
theorem refreshGo_error_prop (k : Ctx) (p : Path) (kinds : List AttrKind) :
    ∀ (c : Cache) ec₀ c' ec, refreshGo k p kinds (c, ec₀) = (c', ec) →
      ec₀.isSuccess = false → c' = c ∧ ec = ec₀ := by
  intro c ec₀ c' ec h h₀
  cases kinds with
  | nil => simp only [refreshGo, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩
  | cons kind rest =>
    rw [refreshGo] at h
    simp only [h₀, Bool.false_eq_true, ite_false] at h
    simp only [Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩

/-- The full specification of `refresh`: either every queried attribute is
stored after the call, or the first error is reported and the attributes
queried before it are stored; the path is preserved ([fs.dir.entry.mods]). -/
theorem refreshGo_spec (k : Ctx) (p : Path) (kinds : List AttrKind) (hnd : kinds.Nodup) :
    ∀ (c : Cache) ec₀ c' ec, refreshGo k p kinds (c, ec₀) = (c', ec) →
      RefreshGoPost k p kinds c ec₀ ec c' := by
  induction kinds with
  | nil =>
    intro c ec₀ c' ec h
    simp only [refreshGo, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, fun j _ => rfl, fun j hj => hj⟩
    cases hs : ec₀.isSuccess with
    | true => exact Or.inl ⟨rfl, fun j hj => nomatch hj⟩
    | false => exact Or.inr ⟨rfl, Or.inl rfl⟩
  | cons kind rest ih =>
    have hnr : kind ∉ rest := (List.nodup_cons.1 hnd).1
    have ih' := ih (List.nodup_cons.1 hnd).2
    intro c ec₀ c' ec h
    rw [refreshGo] at h
    by_cases h₀ : ec₀.isSuccess = true
    · rw [ite_eq_left h₀] at h
      split at h
      · -- the query for `kind` failed: the error is carried through
        rename_i ec' hq
        have hpost := ih' c ec' c' ec h
        have hec : ec = ec' :=
          (refreshGo_error_prop k p rest c ec' c' ec h
            (Ctx.query_error_not_success k kind p ec' hq)).2
        refine ⟨?_, fun j hj => hpost.2.1 j (fun hmem => hj (List.mem_cons_of_mem _ hmem)),
          fun j hj => hpost.2.2 j hj⟩
        rcases hpost.1 with ⟨hs, hok⟩ | ⟨hf, herr⟩
        · rw [hec, Ctx.query_error_not_success k kind p ec' hq] at hs
          exact absurd hs (by simp)
        · exact Or.inr ⟨hf, Or.inr ⟨kind, by simp, by rw [hec]; exact hq⟩⟩
      · -- the query succeeded: its value is stored and the rest is refreshed
        rename_i v hq
        have hv := Ctx.queryCache_ok k kind p v hq
        have hpost := ih' (c.merge v) ec₀ c' ec h
        refine ⟨?_, ?_, fun j hj => hpost.2.2 j (Cache.merge_has_of c v j hj)⟩
        · rcases hpost.1 with ⟨hs, hok⟩ | ⟨hf, herr⟩
          · refine Or.inl ⟨hs, fun j hj => ?_⟩
            rcases List.mem_cons.1 hj with rfl | hj
            · obtain ⟨a, hva⟩ := hv.1
              refine ⟨v, a, hq, hva, ?_⟩
              rw [hpost.2.1 j hnr, Cache.merge_get, hva]
              cases hc : c.get j <;> simp
            · exact hok j hj
          · refine Or.inr ⟨hf, ?_⟩
            rcases herr with rfl | ⟨j, hj, hq'⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, hq'⟩
        · intro j hj
          rw [hpost.2.1 j (fun hmem => hj (List.mem_cons_of_mem _ hmem)), Cache.merge_get]
          rw [hv.2 j (by
            intro heq
            subst heq
            exact hj (by simp))]
          cases hc : c.get j <;> simp
    · -- an error was already pending: nothing is refreshed
      have h₀' : ec₀.isSuccess = false := Bool.eq_false_of_ne _ h₀
      rw [ite_eq_right h₀] at h
      obtain ⟨hc, hec⟩ := Prod.mk.inj h
      subst hc; subst hec
      refine ⟨Or.inr ⟨h₀', Or.inl rfl⟩, fun j _ => rfl, fun j hj => hj⟩

/-- `refresh()`: Stores the current values of the cached attributes of the file
`path()` resolves to; if an error occurs it is reported ([fs.dir.entry.mods]).
The result is the entry and the `error_code` (clear on success). -/
def refreshEc (k : Ctx) (d : DirectoryEntry) : DirectoryEntry × ErrorCode :=
  let r := refreshGo k d.pathObject (refreshedKinds k) ({}, ErrorCode.clear)
  (⟨d.pathObject, r.1⟩, r.2)

/-- The refreshed entry keeps the path object ([fs.dir.entry.mods], refresh). -/
theorem refreshEc_path (k : Ctx) (d : DirectoryEntry) : (refreshEc k d).1.pathObject = d.pathObject := by
  rfl

/-- [fs.dir.entry.mods] `refresh(ec)`, Effects: on success every cached
attribute has its current value; on error the error is reported. -/
theorem refreshEc_spec (k : Ctx) (d : DirectoryEntry) :
    RefreshGoPost k d.pathObject (refreshedKinds k) {} ErrorCode.clear (refreshEc k d).2 (refreshEc k d).1.cache :=
  refreshGo_spec k _ _ (refreshedKinds_nodup k) {} _ _ _ rfl

/-! ## [fs.dir.entry.cons] Constructors -/

/-- `directory_entry(const path& p, error_code& ec)` ([fs.dir.entry.cons]):
\exposid{path-object} is `p`, then `refresh(ec)` is called. On error
`path() == filesystem::path()`. The result is the entry and the final `ec`. -/
def DirectoryEntry.constructEc (k : Ctx) (p : Path) : DirectoryEntry × ErrorCode :=
  let r := refreshEc k ⟨p, {}⟩
  (if r.2.isSuccess then r.1 else ⟨{}, r.1.cache⟩, r.2)

/-- `directory_entry(const path& p)`: the throwing overload; an error is
reported as `filesystem_error` with `p` as its path ([fs.err.report]/2). -/
def DirectoryEntry.construct (k : Ctx) (p : Path) : ThrowingResult DirectoryEntry :=
  match constructEc k p with
  | (e, ec) => if ec.isSuccess then Except.ok e else Except.error ⟨ec, "", some p, none⟩

/-- [fs.dir.entry.cons]/2, Ensures: `path() == p` if no error occurs. -/
theorem DirectoryEntry.constructEc_success (k : Ctx) (p : Path) (e : DirectoryEntry) (ec : ErrorCode)
    (h : constructEc k p = (e, ec)) (ok : ec.isSuccess = true) : e.pathObject = p := by
  simp only [constructEc, Prod.mk.injEq] at h
  obtain ⟨h₁, h₂⟩ := h
  rw [h₂, ite_eq_left ok] at h₁
  rw [← h₁]
  exact refreshEc_path k ⟨p, {}⟩

/-- [fs.dir.entry.cons]/2, Ensures: otherwise `path() == filesystem::path()`. -/
theorem DirectoryEntry.constructEc_error (k : Ctx) (p : Path) (e : DirectoryEntry) (ec : ErrorCode)
    (h : constructEc k p = (e, ec)) (err : ec.isSuccess = false) : e.pathObject = {} := by
  simp only [constructEc, Prod.mk.injEq] at h
  obtain ⟨h₁, h₂⟩ := h
  rw [h₂, ite_eq_right (by rw [err]; simp)] at h₁
  rw [← h₁]
  try rfl

/-- The throwing constructor agrees with the `error_code` constructor when no
error occurs and throws the reported error otherwise. -/
theorem DirectoryEntry.construct_agrees (k : Ctx) (p : Path) :
    DirectoryEntry.construct k p =
      (match constructEc k p with
       | (e, ec) => if ec.isSuccess then Except.ok e
        else Except.error ⟨ec, "", some p, none⟩) := rfl

/-! ## [fs.dir.entry.mods] Modifiers: `assign` and `replace_filename` -/

/-- `assign(const path& p, error_code& ec)`: Equivalent to
\exposid{path-object} = `p`, then `refresh(ec)`. Returns the new entry and
the final `ec`. -/
def DirectoryEntry.assignEc (k : Ctx) (p : Path) : DirectoryEntry × ErrorCode :=
  let r := refreshEc k ⟨p, {}⟩
  (if r.2.isSuccess then r.1 else ⟨p, r.1.cache⟩, r.2)

/-- `assign(const path& p)`: the throwing overload. -/
def DirectoryEntry.assign (k : Ctx) (p : Path) : ThrowingResult DirectoryEntry :=
  match assignEc k p with
  | (e, ec) => if ec.isSuccess then Except.ok e else Except.error ⟨ec, "", some p, none⟩

/-- `replace_filename(const path& p, error_code& ec)`: Equivalent to
\exposid{path-object}`.replace_filename(p)`, then `refresh(ec)`. -/
def DirectoryEntry.replaceFilenameEc (k : Ctx) (d : Path) (p : Path) : DirectoryEntry × ErrorCode :=
  let r := refreshEc k ⟨d.replaceFilename p, {}⟩
  (if r.2.isSuccess then r.1 else ⟨d.replaceFilename p, r.1.cache⟩, r.2)

/-- `replace_filename(const path& p)`: the throwing overload. -/
def DirectoryEntry.replaceFilename (k : Ctx) (d : Path) (p : Path) : ThrowingResult DirectoryEntry :=
  match replaceFilenameEc k d p with
  | (e, ec) => if ec.isSuccess then Except.ok e else Except.error ⟨ec, "", some p, none⟩

/-- [fs.dir.entry.mods] `assign`, Effects: \exposid{path-object} = `p` before
`refresh()`; on error the cached attributes are unspecified. -/
theorem DirectoryEntry.assignEc_path (k : Ctx) (p : Path) (e : DirectoryEntry) (ec : ErrorCode)
    (h : assignEc k p = (e, ec)) : e.pathObject = p := by
  simp only [assignEc, Prod.mk.injEq] at h
  obtain ⟨h₁, _⟩ := h
  split at h₁
  · rw [← h₁]; exact refreshEc_path k ⟨p, {}⟩
  · rw [← h₁]; try rfl

/-- [fs.dir.entry.mods] `replace_filename`, Effects: the path object is the
old one with `p` replacing its filename. -/
theorem DirectoryEntry.replaceFilenameEc_path (k : Ctx) (d p : Path) (e : DirectoryEntry)
    (ec : ErrorCode) (h : replaceFilenameEc k d p = (e, ec)) :
    e.pathObject = d.replaceFilename p := by
  simp only [replaceFilenameEc, Prod.mk.injEq] at h
  obtain ⟨h₁, _⟩ := h
  split at h₁
  · rw [← h₁]; exact refreshEc_path k ⟨d.replaceFilename p, {}⟩
  · rw [← h₁]; try rfl

/-- [fs.dir.entry.mods] `assign`, Throws: as specified in [fs.err.report]: the
throwing overload agrees with the `error_code` overload on success and throws
the reported error otherwise. -/
theorem DirectoryEntry.assign_agrees (k : Ctx) (p : Path) :
    DirectoryEntry.assign k p =
      (match assignEc k p with
       | (e, ec) => if ec.isSuccess then Except.ok e
        else Except.error ⟨ec, "", some p, none⟩) := rfl

/-! ## [fs.dir.entry.obs] Observers -/

/-- [fs.dir.entry.obs]/1: the unqualified names `exists`, `is_block_file`, ...
in the Returns elements denote the members of namespace `std::filesystem`
([fs.op.funcs]), applied to the status. -/
def statusPredicate (k : Ctx) (pred : FileStatus → Bool) (d : DirectoryEntry) : EcResult Bool :=
  (d.statusQuery k).map pred

/-- `exists()` / `exists(ec)`: `exists(this->status())` ([fs.dir.entry.obs]). -/
def DirectoryEntry.existsObserver (k : Ctx) (d : DirectoryEntry) : EcResult Bool :=
  statusPredicate k FileStatus.existsStatus d

/-- `is_block_file()`: `is_block_file(this->status())`. -/
def DirectoryEntry.isBlockFileObserver (k : Ctx) (d : DirectoryEntry) : EcResult Bool :=
  statusPredicate k FileStatus.isBlockFile d

/-- `is_character_file()`: `is_character_file(this->status())`. -/
def DirectoryEntry.isCharacterFileObserver (k : Ctx) (d : DirectoryEntry) : EcResult Bool :=
  statusPredicate k FileStatus.isCharacterFile d

/-- `is_directory()`: `is_directory(this->status())`. -/
def DirectoryEntry.isDirectoryObserver (k : Ctx) (d : DirectoryEntry) : EcResult Bool :=
  statusPredicate k FileStatus.isDirectory d

/-- `is_fifo()`: `is_fifo(this->status())`. -/
def DirectoryEntry.isFifoObserver (k : Ctx) (d : DirectoryEntry) : EcResult Bool :=
  statusPredicate k FileStatus.isFifo d

/-- `is_other()`: `is_other(this->status())`. -/
def DirectoryEntry.isOtherObserver (k : Ctx) (d : DirectoryEntry) : EcResult Bool :=
  statusPredicate k FileStatus.isOther d

/-- `is_regular_file()`: `is_regular_file(this->status())`. -/
def DirectoryEntry.isRegularFileObserver (k : Ctx) (d : DirectoryEntry) : EcResult Bool :=
  statusPredicate k FileStatus.isRegularFile d

/-- `is_socket()`: `is_socket(this->status())`. -/
def DirectoryEntry.isSocketObserver (k : Ctx) (d : DirectoryEntry) : EcResult Bool :=
  statusPredicate k FileStatus.isSocket d

/-- `is_symlink()`: `is_symlink(this->symlink_status())`. -/
def DirectoryEntry.isSymlinkObserver (k : Ctx) (d : DirectoryEntry) : EcResult Bool :=
  (d.symlinkStatusQuery k).map FileStatus.isSymlink

/-- [fs.dir.entry.obs]: every status-based observer returns the predicate
applied to `this->status()`, and reports the error `status()` reports. -/
theorem DirectoryEntry.statusPredicate_spec (k : Ctx) (pred : FileStatus → Bool) (d : DirectoryEntry)
    (b : Bool) (h : statusPredicate k pred d = Except.ok b) :
    ∃ s, d.statusQuery k = Except.ok s ∧ b = pred s := by
  simp only [statusPredicate] at h
  cases hs : d.statusQuery k with
  | ok s => rw [hs] at h; simp only [Except.map] at h; exact ⟨s, rfl, (Except.ok.inj h).symm⟩
  | error e => rw [hs] at h; simp only [Except.map] at h; exact absurd h (by simp)

/-- [fs.dir.entry.obs]: a status observer reports an error only when
`status()` does. -/
theorem DirectoryEntry.statusPredicate_error (k : Ctx) (pred : FileStatus → Bool) (d : DirectoryEntry)
    (ec : ErrorCode) (h : statusPredicate k pred d = Except.error ec) :
    d.statusQuery k = Except.error ec := by
  simp only [statusPredicate] at h
  cases hs : d.statusQuery k with
  | ok s => rw [hs] at h; simp only [Except.map] at h; exact absurd h (by simp)
  | error e => rw [hs] at h; simp only [Except.map] at h; exact (Except.error.inj h) ▸ rfl

/-- [fs.dir.entry.obs] Throws: the throwing overload reports through
`filesystem_error` carrying the entry's path. -/
theorem DirectoryEntry.statusPredicate_throwing (k : Ctx) (pred : FileStatus → Bool) (d : DirectoryEntry) :
    reportAsException (some d.pathObject) none (statusPredicate k pred d) =
      match statusPredicate k pred d with
      | Except.ok b => Except.ok b
      | Except.error ec => Except.error ⟨ec, "", some d.pathObject, none⟩ := by
  cases statusPredicate k pred d <;> rfl

/-- `file_size()`: If cached, the file size attribute value; otherwise
`file_size(path())`. -/
def DirectoryEntry.fileSizeObserver (k : Ctx) (d : DirectoryEntry) : EcResult Uintmax :=
  match d.cache.fileSize with
  | some n => Except.ok n
  | none => k.fileSize d.pathObject

/-- `hard_link_count()`: If cached, the hard link count attribute value;
otherwise `hard_link_count(path())`. -/
def DirectoryEntry.hardLinkCountObserver (k : Ctx) (d : DirectoryEntry) : EcResult Uintmax :=
  match d.cache.hardLinkCount with
  | some n => Except.ok n
  | none => k.hardLinkCount d.pathObject

/-- `last_write_time()`: If cached, the last write time attribute value;
otherwise `last_write_time(path())`. -/
def DirectoryEntry.lastWriteTimeObserver (k : Ctx) (d : DirectoryEntry) : EcResult FileTime :=
  match d.cache.lastWriteTime with
  | some t => Except.ok t
  | none => k.lastWriteTime d.pathObject

/-- `status()`: If cached, the status attribute value; otherwise `status(path())`. -/
def DirectoryEntry.statusObserver (k : Ctx) (d : DirectoryEntry) : EcResult FileStatus :=
  d.statusQuery k

/-- `symlink_status()`: If cached, the symlink status attribute value;
otherwise `symlink_status(path())`. -/
def DirectoryEntry.symlinkStatusObserver (k : Ctx) (d : DirectoryEntry) : EcResult FileStatus :=
  d.symlinkStatusQuery k

/-- [fs.class.directory.entry.general]/2 and [fs.dir.entry.obs]: a cached
attribute is returned by its observer without consulting the file system:
the observer's result is the same under any two contexts. -/
theorem DirectoryEntry.observers_cached (k₁ k₂ : Ctx) (d : DirectoryEntry) :
    (d.cache.fileSize.isSome → d.fileSizeObserver k₁ = d.fileSizeObserver k₂) ∧
    (d.cache.hardLinkCount.isSome → d.hardLinkCountObserver k₁ = d.hardLinkCountObserver k₂) ∧
    (d.cache.lastWriteTime.isSome → d.lastWriteTimeObserver k₁ = d.lastWriteTimeObserver k₂) ∧
    (d.cache.status.isSome → d.statusObserver k₁ = d.statusObserver k₂) ∧
    (d.cache.symlinkStatus.isSome → d.symlinkStatusObserver k₁ = d.symlinkStatusObserver k₂) := by
  simp only [DirectoryEntry.fileSizeObserver, DirectoryEntry.hardLinkCountObserver,
    DirectoryEntry.lastWriteTimeObserver, DirectoryEntry.statusObserver,
    DirectoryEntry.symlinkStatusObserver, DirectoryEntry.statusQuery, DirectoryEntry.symlinkStatusQuery,
    Option.isSome]
  refine ⟨fun hf => ?_, fun hh => ?_, fun hw => ?_, fun hst => ?_, fun hl => ?_⟩
  · cases h : d.cache.fileSize with
    | none => rw [h] at hf; exact absurd hf (by decide)
    | some n => rfl
  · cases h : d.cache.hardLinkCount with
    | none => rw [h] at hh; exact absurd hh (by decide)
    | some n => rfl
  · cases h : d.cache.lastWriteTime with
    | none => rw [h] at hw; exact absurd hw (by decide)
    | some t => rfl
  · cases h : d.cache.status with
    | none => rw [h] at hst; exact absurd hst (by decide)
    | some st => rfl
  · cases h : d.cache.symlinkStatus with
    | none => rw [h] at hl; exact absurd hl (by decide)
    | some st => rfl

/-- [fs.dir.entry.obs] `file_size` Returns: the value is the cached one if
there is one, otherwise what `file_size(path())` reports. -/
theorem DirectoryEntry.fileSizeObserver_spec (k : Ctx) (d : DirectoryEntry) :
    d.fileSizeObserver k = (match d.cache.fileSize with
      | some n => Except.ok n
      | none => k.fileSize d.pathObject) := rfl

/-! ## Equality and ordering ([fs.dir.entry.obs]) -/

/-- `operator<=>(const directory_entry& rhs)`:
\exposid{path-object} `<=>` `rhs.\exposid{path-object}`. -/
def DirectoryEntry.compare (a b : DirectoryEntry) : Ordering :=
  Path.compare a.pathObject b.pathObject

/-- `operator==` and `operator<=>` are consistent: the entries compare equal
exactly when their path objects do. -/
theorem DirectoryEntry.compare_eq_iff (a b : DirectoryEntry) :
    a.compare b = Ordering.eq ↔ (a == b) = true := by
  simp only [DirectoryEntry.compare, beq_eq_decide]
  exact (Path.comparator.cmp_eq _ _).trans decide_eq_true_iff.symm

/-- `compare` is antisymmetric ([fs.dir.entry.obs]). -/
theorem DirectoryEntry.compare_swap (a b : DirectoryEntry) :
    (a.compare b).swap = b.compare a := Path.comparator.cmp_swap _ _

/-- `compare` is transitive ([fs.dir.entry.obs]). -/
theorem DirectoryEntry.compare_trans (a b c : DirectoryEntry) (h₁ : a.compare b = Ordering.lt)
    (h₂ : b.compare c = Ordering.lt) : a.compare c = Ordering.lt :=
  Path.comparator.cmp_trans _ _ _ h₁ h₂

/-- `operator<` (via `operator<=>`) is irreflexive, transitive and total:
a strict total order on the path objects. -/
theorem DirectoryEntry.compare_irrefl (a : DirectoryEntry) : ¬ a.compare a = Ordering.lt :=
  Comparator.lt_irrefl (α := Path) _

/-- `compare` is trichotomous ([fs.dir.entry.obs]). -/
theorem DirectoryEntry.compare_trichotomy (a b : DirectoryEntry) :
    a.compare b = Ordering.lt ∨ a.compare b = Ordering.eq ∨ b.compare a = Ordering.lt :=
  Comparator.trichotomy (α := Path) _ _

/-! ## [fs.dir.entry.io] Inserter -/

/-- The part of `basic_ostream<charT, traits>` the inserter uses: the
inserter for `const filesystem::path&` ([fs.path.io]). -/
structure Ostream where
  /-- `os << p` for a path. -/
  insertPath : Path → List Path → List Path
  /-- The stream's output so far. -/
  buffer : List Path

/-- `operator<<(basic_ostream& os, const directory_entry& d)`: Equivalent to
`return os << d.path();` ([fs.dir.entry.io]/1). -/
def DirectoryEntry.insert (os : Ostream) (d : DirectoryEntry) : Ostream :=
  { os with buffer := os.insertPath d.pathObject os.buffer }

/-- The inserter for an entry is the inserter for its path. -/
theorem DirectoryEntry.insert_eq (os : Ostream) (d : DirectoryEntry) :
    d.insert os = { os with buffer := os.insertPath d.pathObject os.buffer } := rfl

/-! ## Checks -/

#guard ((DirectoryEntry.constructEc exampleCtx "/a/b").1.pathObject = "/a/b")
#guard ((DirectoryEntry.constructEc exampleCtx "/a/b").2 = {})
-- permission denied: the error is reported and the path is empty
#guard ((DirectoryEntry.constructEc exampleCtx "/a/c").1.pathObject = {})
#guard ((DirectoryEntry.constructEc exampleCtx "/a/c").2 = ⟨13, 1⟩)
#guard (DirectoryEntry.construct exampleCtx "/a/c" = .error ⟨⟨13, 1⟩, "", some "/a/c", none⟩)
#guard ((DirectoryEntry.construct exampleCtx "/a/b").map DirectoryEntry.path = .ok "/a/b")
-- refresh stores the cached attributes (file size and status in exampleImpl)
#guard ((refreshEc exampleCtx ⟨"/a/b", {}⟩).1.cache = { fileSize := some 12, status := some ⟨.regular, 0o644⟩ })
#guard ((refreshEc exampleCtx ⟨"/a/c", {}⟩).2 = ⟨13, 1⟩)
#guard ((DirectoryEntry.assignEc exampleCtx "/a/b").1.pathObject = "/a/b")
-- `replace_filename` replaces the filename: "/a" → "/c"
#guard ((DirectoryEntry.replaceFilenameEc exampleCtx "/a" "c").1.pathObject = "/c")
#guard ((DirectoryEntry.replaceFilenameEc exampleCtx "/" "b").1.pathObject = "/b")
-- observers consult the cache when there is one
#guard (DirectoryEntry.existsObserver exampleCtx ⟨"/x", { status := some ⟨.regular, 0⟩ }⟩ = .ok true)
#guard (DirectoryEntry.existsObserver exampleCtx ⟨"/x", {}⟩ = .ok false)
#guard (DirectoryEntry.isDirectoryObserver exampleCtx ⟨"/a/b", {}⟩ = .ok false)
#guard (DirectoryEntry.isDirectoryObserver exampleCtx ⟨"/a", {}⟩ = .ok true)
#guard (DirectoryEntry.isSymlinkObserver exampleCtx ⟨"/l", {}⟩ = .ok true)
#guard (DirectoryEntry.fileSizeObserver exampleCtx ⟨"/a/b", { fileSize := some 7 }⟩ = .ok 7)
#guard (DirectoryEntry.fileSizeObserver exampleCtx ⟨"/a/b", {}⟩ = .ok 12)
#guard (DirectoryEntry.hardLinkCountObserver exampleCtx ⟨"/a/b", {}⟩ = .ok 1)
#guard (DirectoryEntry.lastWriteTimeObserver exampleCtx ⟨"/a/b", {}⟩ = .ok 3)
#guard (DirectoryEntry.statusObserver exampleCtx ⟨"/a/c", {}⟩ = .error ⟨13, 1⟩)
#guard (DirectoryEntry.compare ⟨"a", {}⟩ ⟨"b", { fileSize := some 1 }⟩ = .lt)
#guard (((⟨"a", {}⟩ : DirectoryEntry) == ⟨"a", { fileSize := some 1 }⟩) = true)
#guard ((DirectoryEntry.insert ⟨fun p buf => p :: buf, []⟩ ⟨"/a/b", {}⟩).buffer = [("/a/b" : Path)])
-- [fs.class.directory.entry.general]/4: a stale cached value is used until refresh
#guard (DirectoryEntry.lastWriteTimeObserver exampleCtx ⟨"/a/b", { lastWriteTime := some 99 }⟩ = .ok 99)

end CppStd.Iostreams.Part10

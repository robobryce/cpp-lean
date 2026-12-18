import CppStd.Iostreams.Part10.DirectoryIterator

/-!
# [fs.class.directory.entry.general]/3–4: storing cached attributes directly,
and the cached last-write-time example
-/

namespace CppStd.Iostreams.Part10

/-! ## Direct storage of available attribute values ([fs.class.directory.entry.general]/3) -/

/-- Whether an attribute value has the shape its kind demands. -/
def AttrKind.fits (k : AttrKind) (v : AttrValue) : Bool :=
  match k, v with
  | .fileSize, .uintmax _ => true
  | .hardLinkCount, .uintmax _ => true
  | .lastWriteTime, .time _ => true
  | .status, .status _ => true
  | .symlinkStatus, .status _ => true
  | _, _ => false

/-- [fs.class.directory.entry.general]/3: the cache obtained by storing the
attribute values a directory listing already has available, *directly*. The
function takes no `Ctx`: storing makes no file system query and no call to
`refresh()`. Attributes not available stay uncached. -/
def Cache.ofAvailable (avail : AttrKind → Option AttrValue) : Cache where
  fileSize := match avail .fileSize with
    | some (.uintmax n) => some n
    | _ => none
  hardLinkCount := match avail .hardLinkCount with
    | some (.uintmax n) => some n
    | _ => none
  lastWriteTime := match avail .lastWriteTime with
    | some (.time t) => some t
    | _ => none
  status := match avail .status with
    | some (.status s) => some s
    | _ => none
  symlinkStatus := match avail .symlinkStatus with
    | some (.status s) => some s
    | _ => none

/-- A stored value of fitting shape is read back unchanged. -/
theorem Cache.ofAvailable_get (avail : AttrKind → Option AttrValue) (k : AttrKind)
    (h : ∀ v, avail k = some v → k.fits v = true) :
    (Cache.ofAvailable avail).get k = avail k := by
  rcases hv : avail k with _ | v
  · cases k <;> simp [Cache.ofAvailable, Cache.get, hv]
  · have hf : k.fits v = true := h v hv
    cases k <;> cases v <;> simp [Cache.ofAvailable, Cache.get, hv, AttrKind.fits] at hf ⊢

/-- An attribute read from a cache by `get` has the shape its kind demands. -/
theorem Cache.get_fits (c : Cache) (k : AttrKind) (a : AttrValue) (h : c.get k = some a) :
    k.fits a = true := by
  cases k <;> simp only [Cache.get, Option.map_eq_some_iff] at h
  · obtain ⟨n, hn, rfl⟩ := h; cases c; simp [AttrKind.fits]
  · obtain ⟨n, hn, rfl⟩ := h; cases c; simp [AttrKind.fits]
  · obtain ⟨t, hn, rfl⟩ := h; cases c; simp [AttrKind.fits]
  · obtain ⟨s, hn, rfl⟩ := h; cases c; simp [AttrKind.fits]
  · obtain ⟨s, hn, rfl⟩ := h; cases c; simp [AttrKind.fits]

/-- The value of a result, if it succeeded. -/
def EcResult.option (r : EcResult α) : Option α :=
  match r with
  | Except.ok a => some a
  | Except.error _ => none

/-- [fs.class.directory.entry.general]/3: an entry whose cache was filled
directly answers every observer for a stored attribute with the stored value,
whatever the implementation and file system: no file system is consulted, so
no `refresh()` is needed. -/
theorem DirectoryEntry.query_ofAvailable (k₁ k₂ : Ctx) (d : DirectoryEntry)
    (avail : AttrKind → Option AttrValue) (kind : AttrKind) (v : AttrValue)
    (h : avail kind = some v) (hf : kind.fits v = true) :
    (d.withCache (Cache.ofAvailable avail)).query k₁ kind = Except.ok v ∧
      (d.withCache (Cache.ofAvailable avail)).query k₂ kind = Except.ok v := by
  have hget : (d.withCache (Cache.ofAvailable avail)).cache.get kind = some v := by
    show (Cache.ofAvailable avail).get kind = some v
    rw [Cache.ofAvailable_get avail kind (fun w hw => by rw [h] at hw; obtain ⟨rfl⟩ := Option.some.inj hw; exact hf)]
    exact h
  exact DirectoryEntry.query_cached k₁ k₂ (d.withCache (Cache.ofAvailable avail)) kind v hget

/-- The values of the attributes as the file system currently reports them:
`none` for an attribute the implementation does not cache or whose query
fails. -/
def Ctx.currentlyAvailable (k : Ctx) (p : Path) : AttrKind → Option AttrValue :=
  fun kind =>
    if k.impl.caches kind then
      match k.queryCache kind p with
      | Except.ok v => v.get kind
      | Except.error _ => none
    else none

theorem Ctx.currentlyAvailable_of_ok (k : Ctx) (p : Path) (kind : AttrKind) (v : Cache)
    (hc : k.impl.caches kind = true) (hq : k.queryCache kind p = Except.ok v) :
    k.currentlyAvailable p kind = v.get kind := by
  simp only [Ctx.currentlyAvailable, hc, ite_true, hq]

theorem Ctx.currentlyAvailable_of_notCached (k : Ctx) (p : Path) (kind : AttrKind)
    (hc : k.impl.caches kind = false) : k.currentlyAvailable p kind = none := by
  simp only [Ctx.currentlyAvailable, hc]
  rfl

/-- `refreshedKinds` filters the five attribute kinds by `caches`. -/
theorem refreshedKinds_eq (k : Ctx) : refreshedKinds k =
    List.filter (fun kind => k.impl.caches kind)
      [AttrKind.fileSize, .hardLinkCount, .lastWriteTime, .status, .symlinkStatus] := rfl

/-- Whether `kind` is cached is membership in `refreshedKinds`. -/
theorem mem_refreshedKinds_iff (k : Ctx) (kind : AttrKind) :
    kind ∈ refreshedKinds k ↔ k.impl.caches kind = true := by
  rw [refreshedKinds_eq, List.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  cases kind <;> decide

/-- An injective function reflects equality of mapped options. -/
theorem Option.map_inj' {α β : Type} (f : α → β) (x y : Option α)
    (h : Option.map f x = Option.map f y) (hf : ∀ a b, f a = f b → a = b) : x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b => simp at h
  | some a =>
    cases y with
    | none => simp at h
    | some b =>
      have := Option.some.inj h
      rw [hf a b this]

/-- Two caches that agree on every attribute are equal. -/
theorem Cache.ext' (a b : Cache) (h : ∀ kind, a.get kind = b.get kind) : a = b := by
  obtain ⟨fs, hl, lw, st, sl⟩ := a
  obtain ⟨fs', hl', lw', st', sl'⟩ := b
  simp only [Cache.get] at h
  simp only [Cache.mk.injEq]
  refine ⟨Option.map_inj' _ _ _ (h .fileSize) (fun x y hxy => AttrValue.uintmax.inj hxy),
    Option.map_inj' _ _ _ (h .hardLinkCount) (fun x y hxy => AttrValue.uintmax.inj hxy),
    Option.map_inj' _ _ _ (h .lastWriteTime) (fun x y hxy => AttrValue.time.inj hxy),
    Option.map_inj' _ _ _ (h .status) (fun x y hxy => AttrValue.status.inj hxy),
    Option.map_inj' _ _ _ (h .symlinkStatus) (fun x y hxy => AttrValue.status.inj hxy)⟩

/-- [fs.class.directory.entry.general]/3: when the available values are the
current ones and `refresh()` succeeds, a cache filled directly is exactly the
cache `refresh()` stores; so the direct storage spares the call to
`refresh()` without changing any observer's result. -/
theorem Cache.ofAvailable_eq_refresh (k : Ctx) (p : Path)
    (avail : AttrKind → Option AttrValue)
    (h : avail = k.currentlyAvailable p)
    (hs : (refreshEc k ⟨p, {}⟩).2.isSuccess = true) :
    (refreshEc k ⟨p, {}⟩).1.cache = Cache.ofAvailable avail := by
  have hspec := refreshEc_spec k ⟨p, {}⟩
  rcases hspec.1 with ⟨hsucc, hstored⟩ | ⟨herr, _⟩
  · refine Cache.ext' _ _ (fun kind => ?_)
    by_cases hc : k.impl.caches kind = true
    · obtain ⟨v, a, hq, hva, hst⟩ := hstored kind ((mem_refreshedKinds_iff k kind).2 hc)
      have hfit : kind.fits a = true := Cache.get_fits v kind a hva
      have hcur : avail kind = some a := by
        rw [h, Ctx.currentlyAvailable_of_ok k p kind v hc hq, hva]
      rw [Cache.ofAvailable_get avail kind (fun w hw => by
        rw [hcur] at hw; obtain ⟨rfl⟩ := Option.some.inj hw; exact hfit), hcur]
      exact hst
    · have hcf : k.impl.caches kind = false := Bool.eq_false_of_ne _ hc
      have hnomem : kind ∉ refreshedKinds k := fun hmem =>
        absurd ((mem_refreshedKinds_iff k kind).1 hmem) hc
      rw [hspec.2.1 kind hnomem]
      show ({} : Cache).get kind = (Cache.ofAvailable avail).get kind
      rw [h, Cache.ofAvailable_get (k.currentlyAvailable p) kind (fun w hw => by
        rw [Ctx.currentlyAvailable_of_notCached k p kind hcf] at hw
        cases hw), Ctx.currentlyAvailable_of_notCached k p kind hcf]
      cases kind <;> rfl
  · rw [hs] at herr; exact Bool.noConfusion herr

/-- The entry a `directory_iterator` stores for `p`
([fs.class.directory.iterator.general]/9) has the cache `refresh()` would
store; so storing the current values directly yields the same entry as the
iterator does, without any call to `refresh()`. -/
theorem DirectoryEntry.cached_eq_ofAvailable (k : Ctx) (p : Path)
    (hs : (refreshEc k ⟨p, {}⟩).2.isSuccess = true) :
    DirectoryEntry.cached k p = (DirectoryEntry.cached k p).withCache
      (Cache.ofAvailable (k.currentlyAvailable p)) := by
  have h := Cache.ofAvailable_eq_refresh k p (k.currentlyAvailable p) rfl hs
  have h1 : (DirectoryEntry.cached k p).cache = Cache.ofAvailable (k.currentlyAvailable p) := by
    rw [DirectoryEntry.cached_cache]
    exact h
  simp only [DirectoryEntry.cached, DirectoryEntry.mk.injEq, DirectoryEntry.withCache]
  exact ⟨trivial, h1⟩

/-! ## The example ([fs.class.directory.entry.general]/4): cached last write time -/

/-- When `p` resolves to a node and is not denied, all five queries succeed:
every one but `symlink_status` goes through `nodeOf`, and `symlink_status`
only fails when access is denied. -/
theorem Ctx.queries_ok (k : Ctx) (p : Path) (q : Path) (n : FileNode)
    (h : k.fs.nodeOf k.impl p = Except.ok (some (q, n))) (hnot : k.fs.isDenied p = false) :
    (k.fileSize p).isOk ∧ (k.hardLinkCount p).isOk ∧ (k.lastWriteTime p).isOk ∧
      (k.status p).isOk ∧ (k.symlinkStatus p).isOk := by
  simp only [Ctx.fileSize, Ctx.hardLinkCount, Ctx.lastWriteTime, Ctx.status, h]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  simp only [Ctx.symlinkStatus, hnot]
  cases k.fs.lookup p with
  | none => rfl
  | some m => rfl

/-- If `last_write_time(p)` succeeds then `p` resolves to a node and is not
denied. -/
theorem Ctx.nodeOf_ok_of_lastWriteTime (k : Ctx) (p : Path) (t : FileTime)
    (h : k.lastWriteTime p = Except.ok t) :
    ∃ q n, k.fs.nodeOf k.impl p = Except.ok (some (q, n)) ∧ k.fs.isDenied p = false := by
  simp only [Ctx.lastWriteTime] at h
  split at h
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · rename_i q n hq
    refine ⟨q, n, hq, ?_⟩
    simp only [FileSystem.nodeOf] at hq
    split at hq
    · exact absurd hq (by simp)
    · rename_i hnot
      exact (Bool.not_eq_true _).mp hnot

/-- When every queried attribute succeeds, `refresh()` reports no error. -/
theorem refreshGo_success (k : Ctx) (p : Path) : ∀ (kinds : List AttrKind) (c : Cache) (ec : ErrorCode),
    (∀ kind ∈ kinds, ∃ v, k.queryCache kind p = Except.ok v) → ec.isSuccess = true →
    (refreshGo k p kinds (c, ec)).2.isSuccess = true := by
  intro kinds
  induction kinds with
  | nil => intro c ec _ hs; simp [refreshGo, hs]
  | cons kind rest ih =>
    intro c ec hall hs
    obtain ⟨v, hv⟩ := hall kind List.mem_cons_self
    simp only [refreshGo, hs, ite_true]
    rw [hv]
    exact ih _ _ (fun j hj => hall j (List.mem_cons_of_mem _ hj)) hs

/-- If `last_write_time(p)` succeeds, `refresh()` succeeds: all attributes of
`p` can be queried. -/
theorem refreshEc_success_of_lastWriteTime (k : Ctx) (p : Path) (t : FileTime)
    (hq : k.lastWriteTime p = Except.ok t) : (refreshEc k ⟨p, {}⟩).2.isSuccess = true := by
  obtain ⟨q, n, hn, hnot⟩ := Ctx.nodeOf_ok_of_lastWriteTime k p t hq
  have hok := Ctx.queries_ok k p q n hn hnot
  show (refreshGo k p (refreshedKinds k) ({}, ErrorCode.clear)).2.isSuccess = true
  apply refreshGo_success
  · intro kind _
    match kind with
    | .fileSize | .hardLinkCount | .lastWriteTime | .status =>
      simp only [Ctx.queryCache, Ctx.fileSize, Ctx.hardLinkCount, Ctx.lastWriteTime, Ctx.status, hn]
      exact ⟨_, rfl⟩
    | .symlinkStatus =>
      simp only [Ctx.queryCache, Ctx.symlinkStatus, hnot]
      cases k.fs.lookup p <;> exact ⟨_, rfl⟩
  · rfl

/-- The cache `queryCache` yields for the last write time when the query
succeeds. -/
theorem Ctx.queryCache_lastWriteTime (k : Ctx) (p : Path) (t : FileTime)
    (hq : k.lastWriteTime p = Except.ok t) :
    k.queryCache .lastWriteTime p = Except.ok { lastWriteTime := some t } := by
  simp only [Ctx.queryCache, hq]
  rfl

/-- From the `refresh()` postcondition: a successful refresh of an
implementation caching the last write time stores the current time. -/
theorem RefreshGoPost_lastWriteTime_stored {k : Ctx} {p : Path} {c : Cache}
    {ec₀ ec : ErrorCode} {c' : Cache} (hpost : RefreshGoPost k p (refreshedKinds k) c ec₀ ec c')
    (hs : ec.isSuccess = true) (hc : k.impl.caches .lastWriteTime = true) (t : FileTime)
    (hq : k.lastWriteTime p = Except.ok t) : c'.lastWriteTime = some t := by
  rcases hpost.1 with ⟨_, hstored⟩ | ⟨herr, _⟩
  · obtain ⟨v, a, hq'', hva, hst⟩ := hstored .lastWriteTime ((mem_refreshedKinds_iff k _).2 hc)
    rw [Ctx.queryCache_lastWriteTime k p t hq] at hq''
    obtain ⟨rfl⟩ := Except.ok.inj hq''
    have ha : a = .time t := (Option.some.inj hva).symm
    subst ha
    have h1 := hst
    simp only [Cache.get, Option.map_eq_some_iff, AttrValue.time.injEq] at h1
    obtain ⟨a', h2, h3⟩ := h1
    rw [h2, h3]
  · rw [hs] at herr; exact Bool.noConfusion herr

/-- [fs.class.directory.entry.general]/4, first loop: on an implementation that
caches the last write time, the entry the iterator stores holds that time, and
`last_write_time()` on it returns the stored value without any file system
access (the result is the same under any context). -/
theorem DirectoryEntry.cached_lastWriteTime (k : Ctx) (p : Path) (t : FileTime)
    (hc : k.impl.caches .lastWriteTime = true) (hq : k.lastWriteTime p = Except.ok t) :
    (DirectoryEntry.cached k p).cache.lastWriteTime = some t ∧
      ∀ k' : Ctx, (DirectoryEntry.cached k p).lastWriteTimeObserver k' = Except.ok t := by
  have hs := refreshEc_success_of_lastWriteTime k p t hq
  have h := RefreshGoPost_lastWriteTime_stored (refreshEc_spec k ⟨p, {}⟩) hs hc t hq
  have hcache : (DirectoryEntry.cached k p).cache.lastWriteTime = some t := h
  exact ⟨hcache, fun k' => by simp only [DirectoryEntry.lastWriteTimeObserver, hcache]⟩

/-- [fs.class.directory.entry.general]/4: on implementations that do not
cache the last write time, the entries the iterator stores have no cached
time, so `last_write_time()` on them calls `last_write_time(path())`. -/
theorem DirectoryEntry.cached_notCached_lastWriteTime (k : Ctx) (p : Path)
    (hc : k.impl.caches .lastWriteTime = false) :
    (DirectoryEntry.cached k p).cache.lastWriteTime = none ∧
      (DirectoryEntry.cached k p).lastWriteTimeObserver k = k.lastWriteTime p := by
  have hnone := (refreshEc_spec k ⟨p, {}⟩).2.1 .lastWriteTime
    (fun hmem => absurd ((mem_refreshedKinds_iff k _).1 hmem) (by rw [hc]; simp))
  have h1 : (refreshEc k ⟨p, {}⟩).1.cache.lastWriteTime = none := by
    simp only [Cache.get] at hnone
    cases hl : (refreshEc k ⟨p, {}⟩).1.cache.lastWriteTime with
    | none => rfl
    | some a => rw [hl] at hnone; simp at hnone
  refine ⟨h1, ?_⟩
  simp only [DirectoryEntry.lastWriteTimeObserver, DirectoryEntry.cached_cache, h1, DirectoryEntry.cached_path]

/-- [fs.class.directory.entry.general]/4, second loop: after `refresh()`, a
stale cached last write time is replaced by the current one. -/
theorem DirectoryEntry.refresh_lastWriteTime (k : Ctx) (d : DirectoryEntry) (stale : FileTime)
    (hc : k.impl.caches .lastWriteTime = true) (t : FileTime)
    (hq : k.lastWriteTime d.pathObject = Except.ok t) :
    (refreshEc k ⟨d.pathObject, { lastWriteTime := some stale }⟩).1.cache.lastWriteTime = some t ∧
      ((refreshEc k ⟨d.pathObject, { lastWriteTime := some stale }⟩).1.lastWriteTimeObserver k
        = Except.ok t) := by
  have hs := refreshEc_success_of_lastWriteTime k d.pathObject t hq
  have h := RefreshGoPost_lastWriteTime_stored (refreshEc_spec k ⟨d.pathObject, { lastWriteTime := some stale }⟩)
    hs hc t hq
  exact ⟨h, by simp only [DirectoryEntry.lastWriteTimeObserver, h]⟩

/-! ## Checks -/

/-- An implementation that caches every attribute, in particular the last
write time. -/
def cachingImpl : Impl := { exampleImpl with caches := fun _ => true }

/-- The example file system under `cachingImpl`. -/
def cachingCtx : Ctx := ⟨cachingImpl, exampleFs⟩

/-- An implementation that caches nothing: every observer is a file system
query. -/
def noCacheImpl : Impl := { exampleImpl with caches := fun _ => false }

/-- The example file system under `noCacheImpl`. -/
def noCacheCtx : Ctx := ⟨noCacheImpl, exampleFs⟩

-- [fs.class.directory.entry.general]/4, first loop, caching implementation: the stored time is used
#guard ((DirectoryEntry.cached cachingCtx "/a/b").cache.lastWriteTime = some 3)
#guard ((DirectoryEntry.cached cachingCtx "/a/b").lastWriteTimeObserver exampleCtx = .ok 3)
-- [fs.class.directory.entry.general]/4: on implementations that do not cache the last write
-- time, both loops call last_write_time
#guard ((DirectoryEntry.cached noCacheCtx "/a/b").cache.lastWriteTime = none)
#guard ((DirectoryEntry.cached noCacheCtx "/a/b").lastWriteTimeObserver noCacheCtx = .ok 3)
#guard ((DirectoryEntry.cached noCacheCtx "/a/b").lastWriteTimeObserver noCacheCtx
  = noCacheCtx.lastWriteTime "/a/b")
-- second loop: the stale value 99 is used until refresh() replaces it by the current time 3
#guard (DirectoryEntry.lastWriteTimeObserver cachingCtx ⟨"/a/b", { lastWriteTime := some 99 }⟩ = .ok 99)
#guard ((refreshEc cachingCtx ⟨"/a/b", { lastWriteTime := some 99 }⟩).1.lastWriteTimeObserver cachingCtx
  = .ok 3)
#guard ((refreshEc cachingCtx ⟨"/a/b", { lastWriteTime := some 99 }⟩).1.cache.lastWriteTime = some 3)
-- [fs.class.directory.entry.general]/3: storing the current values directly gives the cache refresh() stores
#guard ((DirectoryEntry.cached cachingCtx "/a/b").cache
  = Cache.ofAvailable (cachingCtx.currentlyAvailable "/a/b"))
#guard (Cache.ofAvailable (fun _ => none) = Cache.empty)
#guard (((⟨"/x", {}⟩ : DirectoryEntry).withCache
    (Cache.ofAvailable (fun _ => some (.time 7)))).query cachingCtx .lastWriteTime = .ok (.time 7))

end CppStd.Iostreams.Part10

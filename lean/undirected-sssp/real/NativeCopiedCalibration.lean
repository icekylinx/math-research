import NativeCopiedAdmission
import NativeCalibratedWindows

/-! The four-pass spanning tree provides administrative forces for
general copied clock jobs. Its root traversal uses only the numbered
tree weights. A firing's lower bound follows from the actual compiled
rows and these forces. -/

noncomputable section

namespace UndirectedSSSP.NativeCopiedCalibration

open scoped NNReal
open MSTTreeBuilder (Named Good Rooted)
open TruncatedPrim (tagged tail head)
open OriginalOutput (Incident OriginalWalk IsDistance)
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry prepared)
open NativeCopiedSolve (Layout)
open NativeCopiedRows (Copy)
open NativeCopiedReceipts (compiled)
open NativeCopiedAdmission (Seen)
open CompleteNativeGrid (PositiveWidths)
open NativeSelectedPaths (graph)

variable {n m c r : Nat}

/-- One accumulated original-tree distance per leaf. The two recursive
calls update the same dense table in traversal order. -/
def fill (es : OriginalMarks.Original n m) : Named n m → ℝ≥0 → Vector ℝ≥0 n → Vector ℝ≥0 n
  | .vertex v, cost, table => table.set v.val cost v.isLt
  | .join l e r, cost, table => fill es r (cost + (es e.1).cost) (fill es l cost table)

private theorem outside (es : OriginalMarks.Original n m) (t : Named n m) (v : Fin n)
    (absent : v ∉ t.sites) (cost : ℝ≥0) (table : Vector ℝ≥0 n) :
    (fill es t cost table).get v = table.get v := by
  induction t generalizing cost table with
  | vertex x =>
    have different : x ≠ v := by
      intro same
      exact absent (by simp [Named.sites,same])
    exact Vector.getElem_set_ne x.isLt v.isLt (fun eq => different (Fin.ext eq))
  | join l e r il ir =>
    have both := Finset.notMem_union.mp absent
    exact (ir both.2 _ _).trans (il both.1 _ _)

private theorem dart (es : OriginalMarks.Original n m) (e : TruncatedPrim.Dart m) :
    Incident (graph es) e.1 (tail (tagged es) e) (es e.1).cost (head (tagged es) e) := by
  refine ⟨(HardeningPipeline.edges es).get e.1,rfl,?_,?_⟩
  · simp
  · cases dir : e.2 <;> simp [tail,head,dir,tagged]

private theorem reached {es : OriginalMarks.Original n m} {ids : List (Fin m)} {t : Named n m}
    (good : Good (tagged es) ids t) {s : Fin n} {cost : ℝ≥0} (prefixPath : OriginalWalk (graph es) s t.root cost)
    (table : Vector ℝ≥0 n) (v : Fin n) (present : v ∈ t.sites) :
    OriginalWalk (graph es) s v ((fill es t cost table).get v) := by
  induction good generalizing cost table v with
  | vertex x =>
    obtain rfl : v = x := Finset.mem_singleton.mp present
    simpa only [Named.root,fill,show (table.set v.val cost v.isLt).get v = cost from Vector.getElem_set_self v.isLt]
      using prefixPath
  | @join l r hl hr e _ fromRoot toRoot separate il ir =>
    rcases Finset.mem_union.mp present with left | right
    · have away := fun hit => Finset.disjoint_left.mp separate left hit
      rw [fill,outside es r v away]
      exact il prefixPath table v left
    · have step : Incident (graph es) e.1 l.root (es e.1).cost r.root := by
        rw [← fromRoot,← toRoot]
        exact dart es e
      exact ir (prefixPath.snoc step trivial) _ v right

private theorem at_root {es : OriginalMarks.Original n m} {ids : List (Fin m)} {t : Named n m}
    (good : Good (tagged es) ids t) (cost : ℝ≥0) (table : Vector ℝ≥0 n) :
    (fill es t cost table).get t.root = cost := by
  induction good generalizing cost table with
  | vertex x => exact Vector.getElem_set_self x.isLt
  | @join l r _ _ e _ _ _ separate il _ =>
    have away : l.root ∉ r.sites := fun h => Finset.disjoint_left.mp separate (MSTTreeBuilder.root_mem _) h
    change (fill es r _ (fill es l cost table)).get l.root = cost
    rw [outside es r l.root away,il]

def upper {es : OriginalMarks.Original n m} {s : Fin n} {k : Nat} (p : OriginalMarks.Prepared es s k) :
    Vector ℝ≥0 n := fill es p.tree.tree 0 (Vector.replicate n 0)

theorem upper_attained {es : OriginalMarks.Original n m} {s : Fin n} {k : Nat} (p : OriginalMarks.Prepared es s k)
    (v : Fin n) : OriginalWalk (graph es) s v ((upper p).get v) :=
  reached p.tree.valid (p.tree.root.symm ▸ .nil) _ v (p.tree.allSites ▸ Finset.mem_univ v)

theorem upper_source {es : OriginalMarks.Original n m} {s : Fin n} {k : Nat} (p : OriginalMarks.Prepared es s k) :
    (upper p).get s = 0 := by
  have root : p.tree.tree.root = s := p.tree.root
  change (fill es p.tree.tree 0 (Vector.replicate n 0)).get s = 0
  exact (congrArg (fill es p.tree.tree 0 (Vector.replicate n 0)).get root).symm.trans (at_root p.tree.valid 0 _)

variable {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  {q : mask.Quotient} {params : Parameters}

abbrev roleForce (q : mask.Quotient) (params : Parameters) (a : Copy q.addresses.size c) : ℝ :=
  NativeCalibratedWindows.roleForce (geometry q params) (upper (prepared q params)) a.role

/-- Copy force and destination decoding are installed before computing the
root's entry extrema and uniform native grid. -/
def gridJob (L : Layout q params c r) (j : NativeCopiedForest.Job q.addresses.size c r)
    (positive : PositiveWidths j.original.tree) : NativeCopiedForest.Job q.addresses.size c r := by
  let location := { j.original.location with ports := { j.original.location.ports with
    destination := fun f => Copy.decode L.source f.address } }
  let backed := { j.original with location := location, force := fun _ => roleForce q params }
  exact ⟨CompleteNativeGrid.uniformJob backed positive,j.root,j.named⟩

def calibrate (L : Layout q params c r) (positive : ∀ j ∈ L.jobs, PositiveWidths j.original.tree) :
    Layout q params c r where
  sourceSlot := L.sourceSlot
  placement := L.placement
  permits := L.permits
  seeds := L.seeds
  jobs := L.jobs.attach.map (fun j => gridJob L j.val (positive _ j.property))
  templates := by
    intro job member
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp member
    exact L.templates j.val j.property

/-- The copied job's force is constructed from the input tree and has
the true role baseline as a mathematical lower bound. -/
theorem calibrated (L : Layout q params c r) (positive : ∀ j ∈ L.jobs, PositiveWidths j.original.tree)
    (dist : Fin q.addresses.size → ℝ≥0) (metric : ∀ v, IsDistance (graph q.numerical) q.source v (dist v))
    (job : NativeRootForest.Job (Copy q.addresses.size c) (Copy q.addresses.size c))
    (member : job ∈ NativeCopiedAdmission.jobs (calibrate L positive)) :
    job.Calibrated (NativeCopiedRows.baselines (geometry q params) dist metric c)
      (graph q.numerical) q.source Copy.site := by
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp member
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
  intro book _ a
  change (NativeCopiedRows.baselines (geometry q params) dist metric c).baseline
    (j.val.original.location.ports.template a).address ≤ roleForce q params a
  rw [L.templates _ j.property]
  change (NativeCopiedRows.baselines (geometry q params) dist metric c).baseline a.index.val ≤ _
  rw [NativeCopiedRows.baseline_eq]
  exact NativeCalibratedWindows.force_ge _ _ (upper_attained _) _ metric _

private theorem registered (L : Layout q params c r) (positive : ∀ j ∈ L.jobs, PositiveWidths j.original.tree)
    (job : NativeRootForest.Job (Copy q.addresses.size c) (Copy q.addresses.size c))
    (member : job ∈ NativeCopiedAdmission.jobs (calibrate L positive)) :
    NativePrices.Registered job.location.ports (compiled (calibrate L positive)) := by
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp member
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
  intro batch present row belongs y target _
  obtain ⟨a,rfl⟩ := NativeCopiedRows.targets_actual _ _ _ _ batch present row belongs y target
  change (j.val.original.location.ports.template (Copy.decode L.source a.index)).address = a.index.val
  rw [Copy.decode_index,L.templates _ j.property]
  rfl

/-- All real observations of the rebuilt layout respect their logical
baselines. The conclusion applies to soft J/E/H as well as hard sites. -/
theorem seen_lower (L : Layout q params c r) (positive : ∀ j ∈ L.jobs, PositiveWidths j.original.tree)
    (dist : Fin q.addresses.size → ℝ≥0) (metric : ∀ v, IsDistance (graph q.numerical) q.source v (dist v))
    {a : Copy q.addresses.size c} (o : Seen (calibrate L positive) a) :
    (NativeRoles.baselines (geometry q params) dist metric).baseline a.role.index.val ≤ o.record.1.key := by
  let rebuilt := calibrate L positive
  let prices := NativeCopiedRows.baselines (geometry q params) dist metric c
  let seed := GraphForest.initial (A := Copy q.addresses.size c) rebuilt.source
  have start : NativePrices.BookOK prices (graph q.numerical) q.source Copy.site seed :=
    ⟨⟨PhysicalBusiness.initial_sound _ _ _ rebuilt.source rfl,fun _ h => by contradiction⟩,fun _ h => by contradiction⟩
  have checked := NativeRootForest.run_priced (compiled rebuilt) prices metric
    (NativeCopiedRows.typed _ params.guard rebuilt.placement rebuilt.permits dist metric) rebuilt.seeds
    (NativeCopiedAdmission.jobs rebuilt) (registered L positive) (calibrated L positive dist metric) seed start
  have bound := checked.1.2 _ o.logged.event
  change prices.baseline o.record.1.address ≤ o.record.1.key at bound
  rw [o.address,NativeCopiedRows.baseline_eq] at bound
  exact bound

/-- The input job order is preserved, including gaps between root IDs. -/
theorem ordered (L : Layout q params c r) (positive : ∀ j ∈ L.jobs, PositiveWidths j.original.tree)
    (prior : NativeCopiedAdmission.Ordered L) : NativeCopiedAdmission.Ordered (calibrate L positive) := by
  change ((L.jobs.attach.map _).map IndexedRootForest.Job.original).Pairwise _
  simp only [List.pairwise_map]
  have attached : (L.jobs.attach.map Subtype.val).Pairwise (fun x y => x.original.id < y.original.id) := by
    rw [List.attach_map_subtype_val]
    exact (List.pairwise_map (f := IndexedRootForest.Job.original)).mp prior
  exact (List.pairwise_map (f := Subtype.val)).mp attached

/-- A real installed leaf of an input job is covered by the grid of its
calibrated copy, for every incoming book on this positive quotient. -/
theorem covers (L : Layout q params c r) (positive : ∀ j ∈ L.jobs, PositiveWidths j.original.tree)
    (j : NativeCopiedForest.Job q.addresses.size c r) (present : j ∈ L.jobs) (a : Copy q.addresses.size c)
    (home : j.original.id = L.placement.root a) (owned : j.original.handles.Owns a)
    (inverse : ∀ pos x, j.original.location.handle pos = some x → j.original.location.address x = pos)
    (installed : ∀ x, j.original.handles.Owns x → NativeCalendarCoverage.Installed j.original.location x) :
    NativeCopiedAdmission.Covers (calibrate L positive) a := by
  let job := gridJob L j (positive _ present)
  have mem : job ∈ (calibrate L positive).jobs :=
    List.mem_map.mpr ⟨⟨j,present⟩,List.mem_attach ..,rfl⟩
  refine ⟨job.original,List.mem_map.mpr ⟨job,mem,rfl⟩,home,owned,fun book => ?_⟩
  apply CompleteNativeGrid.uniform_job_covers
  · exact inverse
  · exact installed

/-- Only the writer upper key and the receiver's logical lower baseline
enter a same-root payment. The receiver's actual key is derived from the
execution and can exceed its baseline. -/
theorem paid (L : Layout q params c r) (positive : ∀ j ∈ L.jobs, PositiveWidths j.original.tree)
    (dist : Fin q.addresses.size → ℝ≥0) (metric : ∀ v, IsDistance (graph q.numerical) q.source v (dist v))
    {a b : Copy q.addresses.size c} (x : Seen (calibrate L positive) a) (y : Seen (calibrate L positive) b)
    (same : y.root = x.root) (nonnegative : ProxyCalendar.ObservedForest.Nonnegative x.root.job.tree)
    (bound : ℝ) (writer : x.record.1.key ≤ bound)
    (gap : bound + ProxyCalendar.ObservedForest.barrier x.sample.reading.address
      ((same ▸ y.sample : NativePhysicalCalendar.Sample _ _ x.root.job.tree).reading.address) <
      (NativeRoles.baselines (geometry q params) dist metric).baseline b.role.index.val) :
    NativeCopiedAdmission.Paid x y :=
  .same same nonnegative (((add_le_add writer le_rfl).trans_lt gap).trans_le (seen_lower L positive dist metric y))

end UndirectedSSSP.NativeCopiedCalibration

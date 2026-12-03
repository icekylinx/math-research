import DualIndexedForest
import ForcedCrossingMarks
import ForcedCrossingNative

/-! Compute the actual marking and body geometry for the forced crossing,
replay the explicit ordered native jobs with indexed activation, quotes,
and physical writer dispatch, and check the recovered original-edge tree. -/

noncomputable section

namespace UndirectedSSSP.ForcedCrossingEndToEnd

open scoped NNReal
open ForcedCrossingRegression (numbered)
open NativeSelectedPaths (IsHard Context hard entry)
open ForcedCrossingMarks (original mark)
open NativeRoles (Address)

private def reindexPrepared {n m k : Nat} {s : Fin n} {a b : OriginalMarks.Original n m}
    (eq : a = b) (p : OriginalMarks.Prepared a s k) : OriginalMarks.Prepared b s k := by
  cases eq
  exact p

private def reindexGeometry {n m k : Nat} {s : Fin n} {a b : OriginalMarks.Original n m}
    (eq : a = b) {p : OriginalMarks.Prepared a s k} (g : HardeningPipeline.Geometry a p) :
    HardeningPipeline.Geometry b (reindexPrepared eq p) := by
  cases eq
  exact g

private theorem reindex_hard {n m k : Nat} {s : Fin n} {a b : OriginalMarks.Original n m}
    (eq : a = b) {p : OriginalMarks.Prepared a s k} (g : HardeningPipeline.Geometry a p) (v : Fin n) :
    IsHard (reindexGeometry eq g) v ↔ IsHard g v := by
  cases eq
  rfl

private theorem reindex_none {n m k : Nat} {s : Fin n} {a b : OriginalMarks.Original n m}
    (eq : a = b) {p : OriginalMarks.Prepared a s k} (g : HardeningPipeline.Geometry a p) (v : Fin n) :
    (reindexGeometry eq g).owner.get v = none ↔ g.owner.get v = none := by
  cases eq
  rfl

private theorem reindex_apart {n m k : Nat} {s : Fin n} {a b : OriginalMarks.Original n m}
    (eq : a = b) {p : OriginalMarks.Prepared a s k} (g : HardeningPipeline.Geometry a p) (x y : Fin n) :
    (reindexGeometry eq g).owner.get x ≠ (reindexGeometry eq g).owner.get y ↔ g.owner.get x ≠ g.owner.get y := by
  cases eq
  rfl

private theorem hard_no_owner {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    (p : OriginalMarks.Prepared es s k) (pos : ∀ i, 0 < (es i).cost) (hk : 0 < k) (d : Nat) (hd : 0 < d)
    (G A multiplier : ℝ≥0) (scale : ℝ≥0 → ℝ≥0) (v : Fin n) :
    let g := HardeningPipeline.geometry p pos hk d hd G A multiplier scale
    IsHard g v → g.owner.get v = none := by
  intro g marked
  have hardV : g.stage.marking.hard.get v = true := by
    simpa only [IsHard,NativeRoles.table_read,HardeningPipeline.Stage.hard] using marked
  let data := g.stage.marking
  let labels := NativeBodies.labels (HardeningPipeline.edges es) data.keep data.hard data.tags
  let slots := NativeBodies.sparse labels data.hard data.tags
  let dense := NativeBodies.dense slots
  change dense.owner.get v = none
  cases found : dense.owner.get v with
  | none => rfl
  | some i =>
    have member := (dense.maps v (dense.roots.get i)).mpr ⟨i,found,rfl⟩
    have active := ((NativeBodies.sparse_read labels data.hard data.tags v (dense.roots.get i)).mp member).1
    change NativeBodies.active g.stage.marking.hard g.stage.marking.tags v = true at active
    simp [NativeBodies.active,hardV] at active

variable {W G A multiplier : ℝ≥0} (long : 1 ≤ W) (scale : ℝ≥0 → ℝ≥0)

def geometry :=
  reindexGeometry (ForcedCrossingMarks.original_eq_numbered W) (ForcedCrossingMarks.geometry W G A multiplier long scale)

theorem marked (bridge : 4*G < W) (v : Fin 7) :
    IsHard (geometry (G := G) (A := A) (multiplier := multiplier) long scale) v ↔ ForcedCrossingRegression.hard v :=
  (reindex_hard _ _ v).trans (ForcedCrossingMarks.geometry_hard W G A multiplier long bridge scale v)

private theorem owners (bridge : 4*G < W) (v : Fin 7) :
    (geometry (G := G) (A := A) (multiplier := multiplier) long scale).owner.get v = none ↔
      IsHard (geometry (G := G) (A := A) (multiplier := multiplier) long scale) v := by
  let g := ForcedCrossingMarks.geometry W G A multiplier long scale
  rw [geometry,reindex_none,reindex_hard]
  constructor
  · intro unowned
    by_cases h : IsHard g v
    · exact h
    · have soft : mark v = false := by
        apply Bool.eq_false_of_not_eq_true
        intro atMark
        exact h ((ForcedCrossingMarks.geometry_hard W G A multiplier long bridge scale v).mpr
          ((ForcedCrossingMarks.mark_iff v).mp atMark))
      obtain ⟨i,inBody,_⟩ := ForcedCrossingMarks.geometry_singleton W G A multiplier long bridge scale v soft
      rw [unowned] at inBody
      contradiction
  · exact hard_no_owner (ForcedCrossingMarks.oldPrepared W) (ForcedCrossingMarks.all_positive W long)
      (by decide) 2 (by decide) G A multiplier scale v

theorem apart (bridge : 4*G < W) :
    (geometry (G := G) (A := A) (multiplier := multiplier) long scale).owner.get 1 ≠
      (geometry (G := G) (A := A) (multiplier := multiplier) long scale).owner.get 2 := by
  rw [geometry,reindex_apart]
  obtain ⟨i,j,left,right,different⟩ := ForcedCrossingMarks.geometry_crossing_owners W G A multiplier long bridge scale
  exact fun eq => different (Option.some.inj (left.symm.trans (eq.trans right)))

private theorem reindex_radius {n m k : Nat} {s : Fin n} {a b : OriginalMarks.Original n m}
    (eq : a = b) {p : OriginalMarks.Prepared a s k} (g : HardeningPipeline.Geometry a p) (v : Fin n) :
    (reindexGeometry eq g).stage.radii.label v = g.stage.radii.label v := by
  cases eq
  rfl

theorem radius (bridge : 4*G < W) (v : Fin 7) :
    (geometry (G := G) (A := A) (multiplier := multiplier) long scale).stage.radii.label v =
      ForcedCrossingMarks.price v := by
  rw [geometry,reindex_radius,ForcedCrossingMarks.geometry_radii W G A multiplier long bridge scale]

private theorem indexed_templates {k : Nat} {p : OriginalMarks.Prepared (numbered W) (0 : Fin 7) k}
    (g : HardeningPipeline.Geometry (numbered W) p) :
    ∀ j ∈ ForcedCrossingJobs.indexedJobs g,
      DualIndexedForest.Templates g ForcedCrossingJobs.placement j.original.location.ports := by
  intro j member
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp member
  exact DualIndexedForest.templates_ports g ForcedCrossingJobs.placement v.val (fun _ => 0)

/-- Execute the ordered jobs with indexed activation, quotes, and writer
buckets. The only seeded root is the original source. -/
def indexedReplay (compare : DecidableLE ℝ) (factor : ℝ≥0) : NativeRootForest.Result (Address 7) (Address 7) :=
  let g := geometry (G := G) (A := A) (multiplier := multiplier) long scale
  let context := ForcedCrossingJobs.context g factor
  (DualIndexedForest.run compare g ForcedCrossingJobs.placement context.rows
    (ForcedCrossingJobs.indexed_registered g factor) context.seeds (ForcedCrossingJobs.indexedJobs g)
    (indexed_templates g) (GraphForest.initial (hard (0 : Fin 7)))
    (by simp [IndexedRootForest.RoutedArchive,GraphForest.initial])).output

theorem indexed_exact (compare : DecidableLE ℝ) (factor : ℝ≥0) :
    indexedReplay (G := G) (A := A) (multiplier := multiplier) long scale compare factor =
      (ForcedCrossingJobs.context (geometry (G := G) (A := A) (multiplier := multiplier) long scale) factor).run := by
  let g := geometry (G := G) (A := A) (multiplier := multiplier) long scale
  let context := ForcedCrossingJobs.context g factor
  have exactRun := DualIndexedForest.run_initial_exact compare g ForcedCrossingJobs.placement context.rows
    (ForcedCrossingJobs.indexed_registered g factor) context.seeds (ForcedCrossingJobs.indexedJobs g)
    (indexed_templates g) (hard (0 : Fin 7))
  rw [ForcedCrossingJobs.original_jobs] at exactRun
  exact exactRun

/-- Read the indexed run's final banks, solve the induced soft bodies,
and recover the predecessor tree on the retained original edge IDs. -/
def solve (compare : DecidableLE ℝ) (factor : ℝ≥0) : OutputChecker.Arrays 7 6 ℝ≥0 :=
  let g := geometry (G := G) (A := A) (multiplier := multiplier) long scale
  let body := g.owner.get
  let physical := (indexedReplay (G := G) (A := A) (multiplier := multiplier) long scale compare factor).book.physical
  let es := HardeningPipeline.edges (numbered W)
  let answer := HandledBodyAssembly.assemble es
    (fun v => physical.exterior (entry v)) (fun v => physical.direct (hard v)) body
  TightTreeRecovery.finish es 0 (Vector.ofFn answer)

theorem solve_checked (bridge : 4*G < W) (compare : DecidableLE ℝ) (factor : ℝ≥0) :
    OutputChecker.check (solve (G := G) (A := A) (multiplier := multiplier) long scale compare factor) 0 = true := by
  unfold solve
  rw [indexed_exact]
  exact ForcedCrossingNative.finish_checked factor
    ((marked (A := A) (multiplier := multiplier) long scale bridge 0).mpr (.inl rfl))
    ((marked (A := A) (multiplier := multiplier) long scale bridge 3).mpr (.inr rfl))
    (owners (A := A) (multiplier := multiplier) long scale bridge) (apart (A := A) (multiplier := multiplier) long scale bridge)

theorem second_entry (bridge : 4*G < W) (compare : DecidableLE ℝ) (factor : ℝ≥0) :
    (indexedReplay (G := G) (A := A) (multiplier := multiplier) long scale compare factor).book.physical.exterior (entry 2) =
      some (1+W) := by
  rw [indexed_exact]
  have soft : ((NativeRoles.table (geometry (G := G) (A := A) (multiplier := multiplier) long scale)).get 2).hard = false := by
    apply Bool.eq_false_of_not_eq_true
    intro hardTwo
    exact (by simp [ForcedCrossingRegression.hard] : ¬ ForcedCrossingRegression.hard 2)
      ((marked (A := A) (multiplier := multiplier) long scale bridge 2).mp hardTwo)
  exact ForcedCrossingNative.second_entry factor
    ((marked (A := A) (multiplier := multiplier) long scale bridge 0).mpr (.inl rfl))
    ((marked (A := A) (multiplier := multiplier) long scale bridge 3).mpr (.inr rfl)) soft
    (apart (A := A) (multiplier := multiplier) long scale bridge)

/-- The labels from the indexed execution are the explicit fixture
distances, including the vertices beyond the forced crossing. -/
theorem labels_exact (bridge : 4*G < W) (compare : DecidableLE ℝ) (factor : ℝ≥0) (v : Fin 7) :
    (solve (G := G) (A := A) (multiplier := multiplier) long scale compare factor).labels.get v =
      some (ForcedCrossingRegression.distance W v) := by
  let output := solve (G := G) (A := A) (multiplier := multiplier) long scale compare factor
  have valid : OriginalOutput.Valid (NativeSelectedPaths.graph (numbered W)) 0 output.output :=
    OutputChecker.sound output 0 (solve_checked (A := A) (multiplier := multiplier) long scale bridge compare factor)
  rw [ForcedCrossingRegression.numbered_graph] at valid
  have best := ForcedCrossingRegression.shortest W v
  obtain ⟨d,found,upper⟩ := valid.bound_every_walk best.1
  have exactPrice := le_antisymm upper (best.2 _ (valid.exact found).1)
  exact exactPrice ▸ found


/-- The earlier restricted coverage proof is rejected on the same
computed geometry and ordered jobs used by the indexed replay. -/
theorem forward_rejected (bridge : 4*G < W) (factor : ℝ≥0) :
    ¬ NativeSelectedPaths.ForwardCover
      (ForcedCrossingJobs.context (geometry (G := G) (A := A) (multiplier := multiplier) long scale) factor) :=
  ForcedCrossingRegression.rejects_hardRoute W _
    (marked (A := A) (multiplier := multiplier) long scale bridge)

private theorem reindex_singleton {n m k : Nat} {s : Fin n} {a b : OriginalMarks.Original n m}
    (eq : a = b) {p : OriginalMarks.Prepared a s k} (g : HardeningPipeline.Geometry a p) (v : Fin n) :
    (∃ j : Fin (reindexGeometry eq g).bodyCount, ∀ x, (reindexGeometry eq g).owner.get x = some j ↔ x = v) ↔
      (∃ j : Fin g.bodyCount, ∀ x, g.owner.get x = some j ↔ x = v) := by
  cases eq
  rfl

-- The soft-last condition by itself would require a hard predecessor
-- for the exact entry into the singleton body of vertex 2.
theorem hard_last_rejected (bridge : 4*G < W) (factor : ℝ≥0) :
    ¬ NativeSelectedPaths.ForwardCover
      (ForcedCrossingJobs.context (geometry (G := G) (A := A) (multiplier := multiplier) long scale) factor) := by
  let g := geometry (G := G) (A := A) (multiplier := multiplier) long scale
  obtain ⟨j,one⟩ : ∃ j : Fin g.bodyCount, ∀ x, g.owner.get x = some j ↔ x = 2 := by
    unfold g geometry
    apply (reindex_singleton _ _ _).mpr
    obtain ⟨j,_,one⟩ := ForcedCrossingMarks.geometry_singleton W G A multiplier long bridge scale 2 rfl
    exact ⟨j,one⟩
  exact ForcedCrossingRegression.rejects_softLast W _
    (marked (A := A) (multiplier := multiplier) long scale bridge) j one

end UndirectedSSSP.ForcedCrossingEndToEnd

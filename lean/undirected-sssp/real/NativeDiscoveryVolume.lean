import NativeDiscoveryDirectory

/-! Sum the actual numeric scans across the shared parent's source
and seed dispatch tables. Each descriptor owns a distinct physical
slot, including slots of isolated and singleton components. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativeDiscoveryVolume
open scoped NNReal BigOperators
open NativeGroupProjection (address)
open NativeRosterDirectory (Parent)
open NativeMergeHierarchy (Link)
open NativeDiscoveryDirectory (Cache outgoing roots run)
variable {n v w b : Nat} {I D : Type*} [LinearOrder D]
variable (rs : List (Link n I (Fin b))) (embed : Fin v→Fin n) (height : Fin (b+1)→D)
  (planning : Vector (ShadowCompiler.Row (Fin v) D) w) (price : Fin w→ℝ≥0) (fee : Link n I Nat→ℝ≥0)
variable (cache : Cache rs embed height planning price fee)
local notation "cat" => NativeCatalogBoundaries.catalog rs
local notation "idx" => cache.ready.idx
local notation "sz" => fun p => ((idx).data.get p).size
local notation "pre" => (NativePhysicalPreorder.run (NativeIntegerRouting.state rs)).sites
local notation "rows" => outgoing rs embed height planning price fee cache
local notation "seed" => roots rs embed height planning price fee cache
local notation "execute" => run rs embed height planning price fee cache


theorem seed_count (full : (pre).Perm (List.finRange n)) (p : Parent rs) : (seed p).length=((idx).data.get p).size := by
  change (List.map _ (NativeRootDispatch.read sz cache.ready.seeds p)).length=_
  rw [List.length_map,cache.ready.located,NativeRootDispatch.read_at,List.length_flatMap]
  let name (i : Fin ((idx).data.get p).size) := NativeBufferedForest.initial rs idx ⟨p,i⟩
  let tally (x : Fin n) := ((List.finRange ((idx).data.get p).size).filter (fun i => decide (name i=x))).length
  change ((pre).map tally).sum=_
  rw [( (full).map tally).sum_eq,←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  have count := NativeBucketQueries.bucket_volume name (List.finRange ((idx).data.get p).size)
  rw [List.length_finRange] at count
  simpa only [tally,BusinessIndex.bucketed_at,Option.some.injEq] using count

def source (i : (p : Parent rs) × Fin ((idx).data.get p).size) := address rs (((idx).kids i.1).get i.2)

theorem injective : Function.Injective (source rs embed height planning price fee cache) := by
  intro i h eq
  exact Option.some.inj (((idx).read i.1 i.2).symm.trans ((congrArg (idx).back.get eq).trans ((idx).read h.1 h.2)))

theorem rows_total (full : (pre).Perm (List.finRange n)) : (∑p,∑i,((rows p).get i).length)≤cache.ready.data.arcs.length := by
  classical
  let count (p : Parent rs) (i : Fin ((idx).data.get p).size) := ((rows p).get i).length
  let stored (p : Parent rs) := (cache.ready.edges.get p).length
  have part : (∑a : (p : Parent rs) × Fin ((idx).data.get p).size,count a.1 a.2)≤∑p,stored p := by
    apply Finset.sum_le_sum_of_injOn (source rs embed height planning price fee cache) (injective rs embed height planning price fee cache).injOn (Finset.subset_univ _)
    · exact fun i _ => NativeDiscoveryDirectory.row_count rs embed height planning price fee cache i.1 i.2
    · exact fun _ _ _ => Nat.zero_le _
  rw [Fintype.sum_sigma' count] at part
  refine part.trans_eq ?_
  unfold stored
  rw [cache.ready.retained]
  exact NativeSharedPlanning.route_volume rs embed height planning cache.ready.data pre (full)

theorem work (full : (pre).Perm (List.finRange n)) (start : Parent rs→Fin n) :
    (∑p,(execute p (start p)).ops)≤6*cache.ready.data.arcs.length+12*(cat).entries.length+2*((cat).slots+1) := by
  have local_ (p : Parent rs) : (execute p (start p)).ops≤6*(∑i,((rows p).get i).length)+12*((idx).data.get p).size+2 := by
    have count := seed_count rs embed height planning price fee cache full p
    have work := NativePricedDiscovery.work (rows p) cache.dist (start p) (seed p) (by omega)
    rw [count] at work
    change (execute p (start p)).ops≤_ at work
    omega
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun p _ => local_ p)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at all
  have sparse := rows_total rs embed height planning price fee cache full
  have sizes := (idx).cells
  omega

end UndirectedSSSP.NativeDiscoveryVolume

import NativeOrdinaryMetricRoads
import NativeOrdinaryWriters

/-! Mount the exterior certificate in the same physical graph as the
indexed ordinary writers. Every packet's horizontal scalar comes
directly from the shared LCA cache on this exact certificate. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryHeaderMetric
open scoped NNReal
open NativeClockGaps (Route Leg)
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeMergeHierarchy (Tree Link)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j C : Nat) (pos : 0<C) (q : ℝ≥0)
set_option quotPrecheck false
set_option maxHeartbeats 1500000
local notation "B" => (NativeSubatomEventOrder.schedule es conn s j).length
local notation "K" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph es conn s j) (NativeSubatomZeroNames.zero es conn s j)).1
local notation "S" => (Fin B⊕(Fin m⊕Fin K))
local notation "E" => NativeOrdinaryHeaderSource.source es conn s j C pos q
local notation "st" => NativeIntegerRouting.state E
local notation "v" => NativeIntegerRouting.good E
local notation "U" => NativeSubatomClockRouting.unit es conn s j C pos
local notation "pts" => NativeSubatomPositiveRoutes.anchors es conn s j
local notation "raw" => NativeSubatomBusinessRows.wires es conn s j
local notation "net" => NativeOrdinaryWriters.graph (OriginalSSSP.Graph es) (pts).site raw

def fee := NativeOrdinaryHeaderSource.grade (NativeSubatomScaleSource.fee es conn s j) (NativeSubatomExteriorBridges.fee es conn s j)
local notation "cost" => fun e : Link K S Nat => fee es conn s j e.id
variable (qpos : 0<q) (light : ∀i,(es.get i).weight<2*q)
include qpos light in
theorem link (r : Fin K) (t : Tree K S Nat) (stored : (st).trees.get r=some t) (e : Link K S Nat) (mem : e∈t.links) :
    Nonempty (Route net ((pts).site e.tail) ((pts).site e.head) (fee es conn s j e.id)) ∧
      ∃i : Fin (B+1),e.height=i.val ∧ 0<NativeOrdinaryHeaderSource.width U q i ∧ NativeOrdinaryHeaderSource.width U q i≤q ∧
        fee es conn s j e.id<4*NativeOrdinaryHeaderSource.width U q i := by
  let lv := NativeBucketQueries.levels (B+1)
  have listed : e∈NativeIntegerMerge.ordered lv E := NativeMergeHierarchy.forest_link
    (NativeIntegerMerge.sorted _ _ NativeIntegerRouting.ascending) ((NativeMergeHierarchy.mem_forest _ _).mpr ⟨r,stored⟩) mem
  obtain ⟨a,inA,rfl⟩ := (NativeIntegerMerge.ordered_mem _ _ _).mp listed
  obtain ⟨⟨walk⟩,yes,cap,paid⟩ := NativeOrdinaryHeaderSource.actual es conn s j C pos q qpos light a inA
  exact ⟨⟨NativeOrdinaryWriters.lift (OriginalSSSP.Graph es) (pts).site raw walk⟩,a.height,NativeBucketQueries.levels_read _,yes,cap,paid⟩

def quote := NativeCertificateMetricCache.query st v cost

def roads := NativeOrdinaryMetricRoads.roads net st v cost (pts).site
  (fun r t read e mem => (link es conn s j C pos q qpos light r t read e mem).1)
  (NativeOrdinaryHeaderSource.joined es conn s j C pos q) pts (fun _ => rfl) (fun _ => rfl)

theorem amounts (a b : Fin K) : (roads es conn s j C pos q qpos light a b).horizontal=quote es conn s j C pos q a b ∧
    (roads es conn s j C pos q qpos light a b).vertical=0 := ⟨rfl,rfl⟩

theorem charged (a b : Fin K) : (roads es conn s j C pos q qpos light a b).cost=(quote es conn s j C pos q a b:ℝ) := by
  change (_:ℝ)+(0:ℝ)=_
  exact add_zero _

end UndirectedSSSP.NativeOrdinaryHeaderMetric

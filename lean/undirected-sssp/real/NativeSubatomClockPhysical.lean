import NativeSubatomClockLayers
import NativeBufferedForest

/-! The integer union forest's edges retain their original physical
prices and exact routes after re-bucketing by selected unit. The
shared physical preorder and sparse dispatch are built from that forest. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomClockPhysical
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeMergeHierarchy (Tree Link)
open NativeSubatomPhysicalForest (Slot)
open NativeClockGaps (Leg Route)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j C : Nat) (pos : 0<C)
set_option quotPrecheck false
local notation "E" => NativeSubatomClockRouting.rows es conn s j C pos
local notation "H" => NativeSubatomClockRouting.price es conn s j C pos
local notation "U" => NativeSubatomClockRouting.unit es conn s j C pos
local notation "B" => (NativeSubatomEventOrder.schedule es conn s j).length
local notation "k" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph es conn s j) (NativeSubatomZeroNames.zero es conn s j)).1
local notation "S" => Slot es conn s j
local notation "F" => NativeSubatomPositiveCertificate.forest es conn s j
local notation "G" => OriginalSSSP.Graph es
local notation "pts" => NativeSubatomPositiveRoutes.anchors es conn s j
local notation "fee" => NativeSubatomScaleSource.fee es conn s j
local notation "st" => NativeIntegerRouting.state E
local notation "T" => Tree k S Nat
local notation "plan" => NativeSubatomSparseInput.planning es conn s j
local notation "at_" => NativeSubatomSparseInput.place es conn s j

theorem source (e : Link k S (Fin B)) (seen : e∈E) :
    Nonempty (Route G ((pts).site e.tail) ((pts).site e.head) (fee e.id)) ∧
      0<U e.height ∧ (fee e.id:ℝ)<4*(U e.height:ℝ) := by
  obtain ⟨u,inU,used⟩ := List.mem_flatMap.mp seen
  obtain ⟨t,member,rfl⟩ := List.mem_map.mp inU
  obtain ⟨a,inside,left,right,id,eq⟩ := NativeSubatomOrdinalBands.link U none t e used
  have pay := NativeSubatomScaleSource.price es conn s j t member a inside
  have fits := NativeSubatomClockRouting.calibrated es conn s j C pos t member a inside
  rw [left,right,id,eq,←pay.1]
  exact ⟨⟨(NativeSubatomPositiveCertificate.leg es conn s j t member a inside).path⟩,fits.1,by linarith [pay.2,fits.2.2]⟩

theorem physical (r : Fin k) (t : T) (read : (st).trees.get r=some t) (e : Link k S Nat) (mem : e∈t.links) :
    Nonempty (Route G ((pts).site e.tail) ((pts).site e.head) (fee e.id)) ∧
      ∃i : Fin B,e.height=i.val ∧ 0<U i ∧ (fee e.id:ℝ)<4*(U i:ℝ) := by
  let lv := NativeBucketQueries.levels B
  have stored : e∈NativeIntegerMerge.ordered lv E := NativeMergeHierarchy.forest_link
    (NativeIntegerMerge.sorted _ _ NativeIntegerRouting.ascending) ((NativeMergeHierarchy.mem_forest _ _).mpr ⟨r,read⟩) mem
  obtain ⟨a,inA,rfl⟩ := (NativeIntegerMerge.ordered_mem _ _ _).mp stored
  obtain ⟨w,positive,small⟩ := source es conn s j C pos a inA
  exact ⟨w,a.height,NativeBucketQueries.levels_read _,positive,small⟩

def edges : NativeCertificateOrder.Edges st G pts := fun r t read e mem =>
  ⟨fee e.id,Classical.choice (physical es conn s j C pos r t read e mem).1,0,by simp [NativeSubatomPositiveRoutes.anchors]⟩

theorem paid (r : Fin k) (t : T) (read : (st).trees.get r=some t) (e : Link k S Nat) (mem : e∈t.links) :
    (edges es conn s j C pos r t read e mem).cost=(fee e.id:ℝ) := by
  change (fee e.id:ℝ)+(0:ℝ≥0)=_
  simp

def ready := NativeBufferedForest.prepare E at_ H plan (NativeSubatomClockLayers.acyclic es conn s j C pos)

theorem preorder : (NativePhysicalPreorder.run st).sites.Perm (List.finRange k) :=
  NativePhysicalPreorder.partition st (NativeIntegerRouting.good E) (edges es conn s j C pos)

end UndirectedSSSP.NativeSubatomClockPhysical

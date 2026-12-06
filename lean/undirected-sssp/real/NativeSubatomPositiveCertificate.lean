import NativeSubatomZeroBuckets
import NativeSubatomPositiveRoutes

/-! The normalized source forest owns every genuine zero class exactly
once. Each positive bridge has a physical input route connecting its
zero-class representatives, with the original horizontal charge. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomPositiveCertificate
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeMergeHierarchy (Tree Link)
open NativeSubatomPhysicalForest (Branch Slot)
open NativeSubatomZeroNames (Cell cell)
open NativeSubatomPositiveProjection (build)
open NativeSubatomZeroBuckets (bit root binary)
open NativeScaleRoots (Metric)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "base" => NativeSubatomPhysicalForest.forest es conn s j
local notation "ts" => binary es conn s j
local notation "C" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph es conn s j) (NativeSubatomZeroNames.zero es conn s j)).1
local notation "H" => NativeSubatomPricedForest.fee es conn s j
local notation "key" => cell es conn s j

def forest := (base).map (build es conn s j)
local notation "P" => forest es conn s j
local notation "B" => NativeCutComponents.cuts ts 1

theorem leaves : (P).flatMap Tree.leaves=(B).map (fun t => key (root t)) := by
  simp only [forest,NativeCutComponents.cuts,binary,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro t _
  rw [NativeSubatomPositiveProjection.actual]
  exact NativeSubatomZeroBuckets.groups _ _ _ t

theorem owns (t : Branch es conn s j) (listed : t∈B) : root t∈t.leaves := by
  obtain ⟨u,inU,inT⟩ := List.mem_flatMap.mp listed
  exact NativeSubatomZeroBuckets.rooted t (NativeSubatomZeroBuckets.inside u (NativeSubatomZeroBuckets.good es conn s j u inU) t inT)

theorem partition : ((P).flatMap Tree.leaves).Perm (List.finRange C) := by
  have unique : ((ts).flatMap Tree.leaves).Nodup := (NativeSubatomZeroBuckets.names es conn s j).nodup_iff.mpr (List.nodup_finRange _)
  have one : ((B).flatMap Tree.leaves).Nodup := NativeCutComponents.names ts 1 ▸ unique
  have nd : ((P).flatMap Tree.leaves).Nodup := by
    rw [leaves]
    apply List.pairwise_map.mpr
    apply (List.nodup_flatMap.mp one).2.imp_of_mem
    intro u v inU inV apart eq
    have joined := NativeSubatomZeroBuckets.connected es conn s j eq
    have mem := (NativeCutComponents.component ts unique 1 u inU (root u) (owns es conn s j u inU) (root v)).mp joined
    exact List.disjoint_left.mp apart mem (owns es conn s j v inV)
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange _)).mpr
  intro c
  refine ⟨fun _ => List.mem_finRange _,fun _ => ?_⟩
  let x := NativeSubatomPositiveRoutes.rep es conn s j c
  have all := NativeSubatomPhysicalForest.partition es conn s j
  obtain ⟨t,stored,hasX⟩ := List.mem_flatMap.mp (all.mem_iff.mpr (List.mem_finRange x))
  refine List.mem_flatMap.mpr ⟨build es conn s j t,List.mem_map.mpr ⟨t,stored,rfl⟩,?_⟩
  exact NativeSubatomPositiveRoutes.owner es conn s j c ▸ (NativeSubatomPositiveLeaves.actual es conn s j t stored).1 x hasX

theorem joined (t : Tree C (Slot es conn s j) Metric) (mem : t∈P) : t.Joined := by
  obtain ⟨b,h,rfl⟩ := List.mem_map.mp mem
  exact (NativeSubatomPositiveLeaves.actual es conn s j b h).2

theorem ordered (t : Tree C (Slot es conn s j) Metric) (mem : t∈P) : NativeScaleMass.Ordered t := by
  obtain ⟨b,h,rfl⟩ := List.mem_map.mp mem
  exact NativeSubatomPositiveProjection.order es conn s j b h

def leg (t : Tree C (Slot es conn s j) Metric) (mem : t∈P) (e : Link _ _ Metric) (used : e∈t.links) :
    NativeClockGaps.Leg (OriginalSSSP.Graph es) (NativeSubatomPositiveRoutes.anchors es conn s j) e.tail e.head := by
  refine ⟨e.height.length,Classical.choice ?_,0,by simp [NativeSubatomPositiveRoutes.anchors]⟩
  obtain ⟨b,h,rfl⟩ := List.mem_map.mp mem
  exact ⟨(NativeSubatomPositiveRoutes.leg es conn s j b h e used).path⟩

theorem cost (t : Tree C (Slot es conn s j) Metric) (mem : t∈P) (e : Link _ _ Metric) (used : e∈t.links) :
    (leg es conn s j t mem e used).cost=(e.height.length:ℝ) := by
  change (e.height.length:ℝ)+(0:ℝ≥0)=_
  simp

end UndirectedSSSP.NativeSubatomPositiveCertificate

import NativeOrdinaryAnchorReceipts
import NativeMixedItineraryMetric

/-! Enumerate every true last-to-first crossing issued by strict-cap
discovery. The scalar field uses the registered finish times and local
distance-table entries. Its original-graph leg is retained in the quote. -/

noncomputable section
namespace UndirectedSSSP.NativeClippedBoundaryTape
open scoped NNReal
open OriginalOutput (Graph)
open NativeClockGaps (Anchors)
open NativeCertificateRouter (Quote)
open NativeOrdinaryAnchorReceipts (Registered)
open NativeGroupKeys (Member)
open TruncatedPrim (Connected)
set_option quotPrecheck false
variable {N : Nat} {V J : Type} {G : Graph V ℝ≥0 J} {pts : Anchors (Fin N) V}

structure Row (G : Graph V ℝ≥0 J) (pts : Anchors (Fin N) V) where
  src : Fin N
  dst : Fin N
  width : ℝ≥0
  road : Quote G pts src dst

def issue (p : Registered G pts) (i : Fin p.gaps) : Row G pts :=
  ⟨p.last.get i.castSucc,p.children.anchor.get i.succ,p.unit,
    ⟨⟨p.price i,(p.actual i) ▸ NativeCertificateTrace.nonneg (p.across i)⟩,⟨p.across i,p.actual i⟩⟩⟩

def rows (p : Registered G pts) := (List.finRange p.gaps).map (issue p)

theorem length (p : Registered G pts) : (rows p).length=p.gaps := by simp [rows]

theorem money (p : Registered G pts) :
    ((rows p).map (fun e => (e.road.amount:ℝ))).sum≤10*(p.mass:ℝ)+2*(p.unit:ℝ)*(p.gaps+1:Nat) := by
  change (((List.finRange p.gaps).map (issue p)).map _).sum≤_
  rw [List.map_map]
  change ((List.finRange p.gaps).map p.price).sum≤_
  rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  exact p.charged

variable {n m : Nat} (es : OriginalSSSP.Edges n m) (q : ℝ≥0) (conn : Connected (OriginalLocal.tagged es))
  (s : Fin n) (j C : Nat) (pos : 0<C) (qp : 0<q)
local notation "src" => NativeOrdinarySpanningHeader.source es q conn s j C pos
local notation "plan" => NativeOrdinaryAnchorReceipts.register es q conn s j C pos qp
local notation "P" => NativeSubatomPositiveRoutes.anchors es conn s j
local notation "graph" => NativeOrdinaryWriters.graph (OriginalSSSP.Graph es) (P).site (NativeSubatomBusinessRows.wires es conn s j)
local notation "catalog" => NativeCatalogBoundaries.catalog src

def parent (a : Member src) : List (Row graph P) := (plan a).elim [] rows

def inventory : List (Row graph P) :=
  (catalog).entries.attach.flatMap (parent es q conn s j C pos qp)

theorem volume : (inventory es q conn s j C pos qp).length≤(catalog).entries.length := by
  classical
  let M := NativeOrdinaryAnchorReceipts.sizes es q conn s j C pos
  let parentSize (a : Member src) := (parent es q conn s j C pos qp a).length
  have size (a : Member src) : parentSize a≤M.get (NativeGroupProjection.address src a) := by
    have one := NativeOrdinaryAnchorReceipts.capacity es q conn s j C pos qp a
    change ((plan a).elim [] rows).length≤_
    cases h : plan a with
    | none => exact Nat.zero_le _
    | some p => simpa only [h,Option.elim_some,length] using one
  let scope := (catalog).entries.attach
  have clean : scope.Nodup := List.nodup_attach.mpr (List.Nodup.of_map NativeGroupRosters.Entry.node (catalog).unique)
  have rows : (inventory es q conn s j C pos qp).length=∑a∈scope.toFinset,parentSize a := by
    unfold inventory
    rw [List.length_flatMap,List.sum_toFinset _ clean]
  rw [rows,←NativeOrdinaryAnchorReceipts.sizes_total es q conn s j C pos]
  apply Finset.sum_le_sum_of_injOn (NativeGroupProjection.address src)
    (NativeGroupProjection.address_injective src).injOn (Finset.subset_univ _)
  · exact fun a _ => size a
  · exact fun _ _ _ => Nat.zero_le _

theorem count : (inventory es q conn s j C pos qp).length≤10*n := by
  let k := (NativeBareComponents.partition (NativeSubatomZeroNames.graph es conn s j) (NativeSubatomZeroNames.zero es conn s j)).1
  have bounds := NativeForestCatalog.linear (NativeCatalogBoundaries.trees src) (NativeIntegerRouting.ordered src)
    (NativeForestVolume.all_names (NativeIntegerRouting.state src) (NativeIntegerRouting.good src))
  have cap : k≤4*n+n := by
    have inj : Function.Injective (NativeSubatomPositiveRoutes.rep es conn s j) := fun a b eq =>
      (NativeSubatomPositiveRoutes.owner es conn s j a).symm.trans
        ((congrArg (NativeSubatomZeroNames.cell es conn s j) eq).trans (NativeSubatomPositiveRoutes.owner es conn s j b))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj
  have small : (catalog).entries.length≤2*k := bounds.2.1
  exact (volume es q conn s j C pos qp).trans (by omega)

theorem registered (a : Member src) (p : Registered graph P) (found : plan a=some p) (i : Fin p.gaps) :
    issue p i∈inventory es q conn s j C pos qp := by
  apply List.mem_flatMap.mpr
  refine ⟨a,List.mem_attach _ _,?_⟩
  simp only [parent,found,Option.elim_some,rows]
  exact List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩

theorem source (e : Row graph P) (member : e∈inventory es q conn s j C pos qp) :
    ∃(a : Member src) (p : Registered graph P),plan a=some p ∧ ∃i,issue p i=e := by
  obtain ⟨a,_,listed⟩ := List.mem_flatMap.mp member
  unfold parent at listed
  cases selected : plan a with
  | none => simp [selected] at listed
  | some p =>
    rw [selected] at listed
    obtain ⟨i,_,hit⟩ := List.mem_map.mp listed
    exact ⟨a,p,selected,i,hit⟩

end UndirectedSSSP.NativeClippedBoundaryTape

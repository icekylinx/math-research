import NativeGraftObstructions
import NativePlanningMetric

/-! The scheduled wide forest pays every exterior planning row. A backward
pair has the exact integer meeting height reported by the native LCA index.
If the numerical row were cheaper, the buffered schedule would place the
same two embedded leaves in the forward order. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftExterior
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeMergeHierarchy (Tree)
open NativeWideDefining (Vertex)
open NativeWideBlocks (index)
open NativeWideRows (edges mesh macroRow)
open NativeShadowGroups (embed)
open NativeGraftedClocks (Zone Root)
open NativeZeroGraft (plain item)
open MarkTree (Site)
open OrderedCuts (permits)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient) (limit : Nat)
local notation "old" => NativeShadowMerge.records q limit
local notation "forest" => NativeBufferedForest.run q limit
local notation "plan" => NativeShadowRouting.planning q limit
local notation "window" => NativeGateIndex.table q limit

theorem no_reverse {A : Type*} {xs : List A} {x y : A} (clean : xs.Nodup)
    (forward : [x,y].Sublist xs) (back : [y,x].Sublist xs) : False := by
  induction xs with
  | nil => simp at forward
  | cons a xs ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp clean
    rcases List.sublist_cons_iff.mp forward with tail|⟨rest,eq,within⟩
    · rcases List.sublist_cons_iff.mp back with other|⟨rest,eq,_⟩
      · exact ih unique tail other
      · cases eq
        exact fresh (tail.subset (by simp))
    · cases eq
      rcases List.sublist_cons_iff.mp back with other|⟨rest,eq,_⟩
      · exact fresh (other.subset (by simp))
      · cases eq
        exact fresh (within.subset (by simp))

theorem clean : ((forest).flatMap Tree.leaves).Nodup :=
  (NativeBufferedForest.partition q limit).nodup_iff.mpr (List.nodup_finRange _)

theorem ordered (t : NativeAtomPockets.Pocket q) (kept : t∈forest) : t.Ordered := by
  unfold NativeBufferedForest.run at kept
  rw [NativeBufferedForest.rebuild_eq] at kept
  obtain ⟨a,root,rfl⟩ := List.mem_map.mp kept
  apply NativeIndexedGroups.ordered
  apply NativeIntegerRouting.ordered old
  exact (NativeBufferedCuts.native_roots q limit (NativeRosterDirectory.build old)).mem_iff.mp (List.mem_map_of_mem root)

theorem meeting (t : NativeAtomPockets.Pocket q) (kept : t∈forest) {x y} (different : x≠y)
    {h : Nat} (inclusive : t.Cut (·≤h) x y) (strict : ¬t.Cut (·<h) x y) :
    NativeIntegerRouting.locate old x y=some h := by
  have connected := (NativeBufferedCuts.actual q limit (·≤h) (fun le small => le.trans small) x y).mp ⟨t,kept,inclusive⟩
  obtain ⟨j,read,le⟩ := (NativeIntegerRouting.spec old (·≤h) (fun le small => le.trans small) x y different).mp connected
  have ge : h≤j := by
    by_contra! smaller
    have pre := (NativeIntegerRouting.found old (·<h) (fun le small => le.trans_lt small) x y different j read).mpr smaller
    obtain ⟨u,seen,cut⟩ := (NativeBufferedCuts.actual q limit (·<h) (fun le small => le.trans_lt small) x y).mpr pre
    have eq := NativeCutComponents.unique forest (clean q limit) t u kept seen x (t.cut_inside _ inclusive).1 (u.cut_inside _ cut).1
    exact strict (eq ▸ cut)
  exact le_antisymm le ge ▸ read

variable {q limit} {p : NativeVariableCenters.Prepared q (NativeShadowSeeds.seed q limit) (NativeShadowSeeds.back q limit)}
  {idx : NativeAtomCapIndex.Compiled q limit} {ε : ℝ≥0} {b : NativeAtomBank.Bank q limit p idx ε}
local notation "width" => NativeBufferedWidths.width idx ε
local notation "bank" => NativeWideBlocks.bank (edges q 4) (mesh q 4) (macroRow q)

theorem exterior (r : Root b) (kept : r.raw∈forest) (u v : Site (plain r.shell))
    (a : NativeWideDefining.Row q) (listed : a∈bank)
    (src : embed q (index a.tail)∈(item r.shell u).raw.leaves) (dst : embed q (index a.head)∈(item r.shell v).raw.leaves)
    (fee : ℝ) (bill : (ε:ℝ)/32*(NativeWideBlocks.price (edges q 4) a:ℝ)≤fee) : permits fee u v := by
  have corr : NativeGraftObstructions.Corresponds Zone.raw width r.shell r.raw := by
    rw [r.shell_eq]
    exact NativeGraftObstructions.staged _ _ (NativeGraftedClocks.zone b) (fun _ => rfl) r.raw
  by_contra failed
  have unique := (List.nodup_flatMap.mp (clean q limit)).1 _ kept
  obtain ⟨e,stored,live,short,inside,apart,rev⟩ := NativeGraftObstructions.failed corr (ordered q limit _ kept) unique u v src dst failed
  have diff : embed q (index a.tail)≠embed q (index a.head) := by
    intro same
    rw [same] at rev
    simpa using unique.sublist rev
  have read := meeting q limit _ kept diff inside apart
  have small := NativeBufferedWidths.bounded q limit _ kept e stored
  have scaled := short
  rw [NativeBufferedWidths.width_eq idx ε _ live] at scaled
  have below : NativeWideBlocks.price (edges q 4) a<NativeShadowFinish.price q limit e.height := by
    by_contra! expensive
    have ge : (NativeShadowFinish.price q limit e.height:ℝ)≤NativeWideBlocks.price (edges q 4) a := by exact_mod_cast expensive
    exact (not_le_of_gt scaled) ((mul_le_mul_of_nonneg_left ge (by positivity)).trans bill)
  have mem : NativeShadowGeometry.projected q a∈(NativeShadowSeeds.input q limit).rows :=
    List.mem_map_of_mem listed
  obtain ⟨i,atI⟩ := List.mem_iff_get.mp mem
  have same : (plan).get i=NativeShadowGeometry.projected q a := atI
  have cut : (NativeWideSchedule.boundary q limit i).val=e.height := by
    unfold NativeWideSchedule.boundary NativeSparseComplete.boundary
    rw [same]
    simp only [NativeShadowGeometry.projected,read,Option.map_some,Option.getD_some,NativeIntegerRouting.boundary]
    exact Nat.min_eq_left (by omega)
  have low : ((plan).get i).cost<NativeShadowGroups.height q limit (NativeWideSchedule.boundary q limit i) := by
    rw [same]
    simp only [NativeShadowGroups.height,cut,ite_eq_right live,ite_eq_left (Nat.lt_succ_of_le small)]
    exact (WithTop.coe_lt_coe.mpr (by simpa only [NativeShadowFinish.price,ite_eq_right live] using below))
  have ord := NativeBufferedForest.legal q limit i (by rw [same];exact fun eq => diff (congrArg (embed q) eq)) low
  rw [same] at ord
  exact no_reverse (clean q limit) ord (rev.trans (NativeShadowLeafOrder.span Tree.leaves forest r.raw kept))

end UndirectedSSSP.NativeGraftExterior

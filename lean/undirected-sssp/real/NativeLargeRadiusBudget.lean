import NativeLargeBottlenecks
import NativeAuxiliaryCoordinates

/-! The measured coordinate lies between the true marked-arm bottleneck
and the length of that very arm. Its number of steps is bounded by the
actual pivot-deleted component containing its nonroot vertices. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeRadiusBudget
open scoped NNReal
open OriginalSSSP (Edges)
open OriginalOutput (OriginalWalk)
open TruncatedPrim (Connected)
open Bottleneck (Path)
open ReferenceFineMetrics (Entry Trail)
open NativeLargePivots (Stage)
open NativeLargeOwners (arms kept)
open NativeLargeOwnerPaths (host)
open NativeLargeBottlenecks (Cheap radius)
open NativeLargeAuxiliary (site raw)
open NativeAuxiliaryCoordinates (values)
open LocalArms (Uses)
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)
variable (out : NativeSmallBranchInput.Result (NativeAuxiliaryForest.input p pos))

theorem root_shape {r : Entry n m} {vs ds} (trail : Trail es (kept p) p.marked.get r vs ds)
    (atRoot : p.marked.get r.item.record.site=true) : vs=[r.item.host] ∧ r.item.record.depth=0 := by
  cases trail with
  | root => exact ⟨rfl,rfl⟩
  | step _ _ _ unmarked => exact False.elim (Bool.noConfusion (unmarked.symm.trans atRoot))

theorem inside {r : Entry n m} {vs ds} (trail : Trail es (kept p) p.marked.get r vs ds)
    {y : Fin n} (member : y∈vs) : y=r.item.host ∨ Path (NativeLargePivots.Step p) r.item.record.site y := by
  induction trail with
  | root => exact .inl (List.mem_singleton.mp member)
  | @step old vs ds x i prior e tree clear ih =>
    rcases List.mem_cons.mp member with rfl|prev
    · exact .inr (.nil _)
    · by_cases root : p.marked.get old.item.record.site=true
      · rw [(root_shape p prior root).1] at prev
        exact .inl (List.mem_singleton.mp prev)
      · rcases ih prev with atRoot|route
        · exact .inl atRoot
        · obtain ⟨_,look,_,dir⟩ := e
          obtain rfl := Option.some.inj look
          have first := NativeLargeOwners.first_subset p i tree
          have unmarked := Bool.eq_false_of_not_eq_true root
          rcases dir with ⟨a,b⟩|⟨a,b⟩
          · exact .inr (.cons ⟨(i,true),first,b,a,clear,unmarked⟩ route)
          · exact .inr (.cons ⟨(i,false),first,a,b,clear,unmarked⟩ route)

theorem depth {r : Entry n m} {vs ds} (trail : Trail es (kept p) p.marked.get r vs ds)
    (simple : vs.Nodup) : r.item.record.depth<NativeLargePivots.limit n := by
  by_cases root : p.marked.get r.item.record.site=true
  · rw [(root_shape p trail root).2]
    exact Nat.pow_pos (Nat.succ_pos _)
  · obtain ⟨group,small,complete⟩ := NativeLargePivots.branch p r.item.record.site (Bool.eq_false_of_not_eq_true root)
    have subset : vs.toFinset⊆(r.item.host::group).toFinset := by
      intro x h
      apply List.mem_toFinset.mpr
      rcases inside p trail (List.mem_toFinset.mp h) with eq|path
      · exact List.mem_cons.mpr (.inl eq)
      · exact List.mem_cons_of_mem _ (complete _ path)
    have size := (Finset.card_le_card subset).trans (List.toFinset_card_le _)
    rw [List.toFinset_card_of_nodup simple,List.length_cons,trail.depth.2] at size
    omega

theorem arm_length (x : Fin n) : (arms p x).cost≤(NativeLargePivots.limit n:ℝ≥0)*radius p x := by
  obtain ⟨r,_,_,trail,simple,_,_,fee,len⟩ := NativeLargeBottlenecks.recorded p x
  rw [←len,←fee]
  exact trail.length_le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (depth p trail simple).le) zero_le)

theorem project {r : Entry n m} {vs ds} (trail : Trail es (kept p) p.marked.get r vs ds) :
    OriginalWalk (OriginalSSSP.Graph (raw p pos)) (NativeAuxiliaryForest.root p) (site p r.item.record.site) r.length := by
  induction trail with
  | root x flag =>
    change OriginalWalk _ _ (site p x) 0
    rw [(NativeAuxiliaryCoordinates.at_root p x).mpr flag]
    exact .nil
  | @step old vs ds x i prior e tree clear ih =>
    obtain ⟨eligible,unpaid⟩ := NativeLargeAuxiliary.tree_row p pos tree
    obtain ⟨idx,_,step,cost⟩ := NativeLargeAuxiliary.endpoints p pos eligible e
    have route := ih.snoc step trivial
    change OriginalWalk _ _ (site p x) (old.length+(es.get i).weight)
    simpa only [cost,unpaid,add_zero] using route

theorem physical {x y : Fin n} {c : ℝ≥0} (path : OriginalWalk (OriginalSSSP.Graph es) x y c) : Path (Cheap es c) x y := by
  induction path with
  | nil => exact .nil _
  | @snoc x y a b i _ e _ ih =>
    obtain ⟨_,look,fee,dir⟩ := e
    obtain rfl := Option.some.inj look
    obtain rfl := fee
    exact (ih.mono (fun ⟨k,w,hop⟩ => ⟨k,w.trans (le_add_of_nonneg_right zero_le),hop⟩)).append
      (.cons ⟨i,le_add_of_nonneg_left zero_le,_,rfl,rfl,dir⟩ (.nil _))

theorem bounds (x : Fin n) : radius p x≤(values p pos out).get x ∧
    (values p pos out).get x≤(arms p x).cost ∧ (arms p x).cost≤(NativeLargePivots.limit n:ℝ≥0)*radius p x := by
  obtain ⟨c,small,walk⟩ := NativeAuxiliaryCoordinates.arm p pos out x
  obtain ⟨r,_,_,trail,_,atX,_,_,len⟩ := NativeLargeBottlenecks.recorded p x
  have route := project p pos trail
  rw [atX,len] at route
  exact ⟨(NativeLargeBottlenecks.lowest p (NativeLargeOwnerPaths.path p x).1 (NativeLargeBottlenecks.reverse (physical walk))).trans small,
    (NativeAuxiliaryCoordinates.correct p pos out x).2 _ route,arm_length p x⟩

end UndirectedSSSP.NativeLargeRadiusBudget

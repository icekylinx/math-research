import NativeSoftBodyPacketNames
import NativePhysicalReserveTable

/-! The ordered packet scan is exactly the named part of the local
physical subtree tape used by the recursive program. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodySubtreeTape
open NativeCappedForest (ClockTree)
open AffordablePlacement (Container)
open NativePhysicalReserveTable (subtree embed)
open NativeOldFibers (leaves)
open NativeColdLeaves (listed)
open MarkTree (Site)

theorem mapped (t : ClockTree) (name : Site t→A) :
    listed t name=(leaves t).map name := by
  induction t with
  | vertex => rfl
  | join l w r il ir => simp [listed,leaves,il,ir]

theorem part {t : ClockTree} (c : Container t) (name : Site t→Option A) :
    (listed (subtree c) (fun z => name (embed c z))).filterMap id=
      by classical exact ((leaves t).filter (fun z => decide (c.Holds z))).filterMap name := by
  classical
  induction c with
  | @here g =>
    have all_ : ((leaves g).filter (fun z => decide ((Container.here (tree:=g)).Holds z)))=leaves g :=
      List.filter_eq_self.mpr (fun _ _ => decide_eq_true trivial)
    rw [all_]
    simp [subtree,mapped,embed,List.filterMap_map]
  | @left l w r c ih =>
    simpa [subtree,embed,leaves,Container.Holds,List.filterMap_filter,List.filterMap_append,List.filterMap_map,
      Function.comp_def] using ih (fun x => name (.left x))
  | @right l w r c ih =>
    simpa [subtree,embed,leaves,Container.Holds,List.filterMap_filter,List.filterMap_append,List.filterMap_map,
      Function.comp_def] using ih (fun x => name (.right x))

end UndirectedSSSP.NativeSoftBodySubtreeTape

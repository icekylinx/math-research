import NativeSoftBodyHomeCalendar

/-! Prepare the active-root fallback once, splitting only its own dated
slab by body. The second-date notifications for old roots are excluded
from these callback probe rows. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyHomeDirectory
open NativeSoftBodyHomeCalendar (Event events bucket)
open IndexedPassiveRetirement (Addressing)

def table (addr : Addressing T n) (home : Fin n→Nat) (r : Nat) (tickets : List T) :=
  BusinessIndex.bucketed (bucket r) (events addr home tickets)

def key (owner : Fin n→Option (Fin b)) (home : Fin n→Nat) (cur : Nat) (e : Event n) :=
  if home e.2=cur then owner e.2 else none

def rows (owner : Fin n→Option (Fin b)) (home : Fin n→Nat) (cur : Fin r)
    (tab : Vector (List (Event n)) r) := BusinessIndex.bucketed (key owner home cur.val) (tab.get cur)

theorem source (addr : Addressing T n) (owner : Fin n→Option (Fin b)) (home : Fin n→Nat) (tickets : List T)
    (cur : Fin r) (j : Fin b) (t : T) (listed : t∈tickets) (which : owner (addr.slot t)=some j)
    (today : home (addr.slot t)=cur.val) :
    (cur.val,addr.slot t)∈((rows owner home cur (table addr home r tickets)).get j) := by
  let i := addr.slot t
  have stored : (cur.val,i)∈(table addr home r tickets).get cur := by
    rw [table,BusinessIndex.bucketed_at]
    refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨t,listed,?_⟩,?_⟩
    · simp [i,today]
    · simp [bucket,cur.isLt]
  rw [rows,BusinessIndex.bucketed_at]
  exact List.mem_filter.mpr ⟨stored,by simp [key,today,which]⟩

theorem onlyToday (owner : Fin n→Option (Fin b)) (home : Fin n→Nat) (cur : Fin r)
    (tab : Vector (List (Event n)) r) (j : Fin b) (e : Event n) (seen : e∈(rows owner home cur tab).get j) :
    home e.2=cur.val ∧ owner e.2=some j := by
  rw [rows,BusinessIndex.bucketed_at] at seen
  have selected := of_decide_eq_true (List.mem_filter.mp seen).2
  by_cases yes : home e.2=cur.val
  · exact ⟨yes,by simpa only [key,yes,ite_true] using selected⟩
  · simp [key,yes] at selected

theorem volume (owner : Fin n→Option (Fin b)) (home : Fin n→Nat) (cur : Fin r) (tab : Vector (List (Event n)) r) :
    ((List.finRange b).map (fun j => ((rows owner home cur tab).get j).length)).sum≤(tab.get cur).length :=
  NativeBucketVolume.bucket_mass _ _

theorem total (addr : Addressing T n) (owner : Fin n→Option (Fin b)) (home : Fin n→Nat) (r : Nat)
    (tickets : List T) :
    let tab := table addr home r tickets
    ((List.finRange r).map (fun i => ((List.finRange b).map (fun j => ((rows owner home i tab).get j).length)).sum)).sum≤
      2*tickets.length := by
  let tab := table addr home r tickets
  have count (xs : List (Fin r)) :
      (xs.map (fun i => ((List.finRange b).map (fun j => ((rows owner home i tab).get j).length)).sum)).sum≤
        (xs.map (fun i => (tab.get i).length)).sum := by
    induction xs with
    | nil => exact le_rfl
    | cons i xs ih => exact Nat.add_le_add (volume owner home i tab) ih
  apply (count (List.finRange r)).trans
  simpa only [NativeSoftBodyHomeCalendar.mass,NativeSoftBodyHomeCalendar.arrange,List.map_map,Function.comp_def,tab,table] using
    NativeSoftBodyHomeCalendar.bound addr home r tickets

end UndirectedSSSP.NativeSoftBodyHomeDirectory

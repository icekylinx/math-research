import NativeSoftBodyLocalNumbers
import NativeSoftBodyHomeTemplates

/-! Instantiate a native donor plan at the length of its own dated body
row. Every stored ticket is a physical address from that row. The old
root's callback slots still determine the observed compressed spine. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyLocalTemplates
open MarkTree (Site)
open NativeColdOffers (Handles)
open IndexedPassiveRetirement (Addressing)
open NativeSoftBodyGrowingSupport (callback buckets)
open NativeSoftBodyGrowingDirectory (Template Plan)
open NativeSoftBodyLocalNumbers (Rows)
variable {T A : Type} {g : MarkTree.Tree ℝ} (addr : Addressing T n)
variable (loc : NativePhysicalCalendar.Addressing A T g) (body : Site g→Option (Fin b))

def physical (x : Fin n) := loc.address (loc.ports.ticket (addr.decode x))

def make (names : Array (Fin n)) (callbacks : List (Site g)) : Template names.size g :=
  let sites := names.toVector.map (physical addr loc)
  let v := NativeSoftBodyGrowingSupport.view (callbacks++sites.toList)
  let p := NativeWarmPaths.spine (NativeCutPatches.index v.tree)
  let center := NativeSoftBodyFusedMaster.center p
  ⟨v,p,sites.map (fun x => (v.project x).getD center),0⟩

theorem located (names : Array (Fin n)) (callbacks : List (Site g)) (i : Fin names.size) :
    let t := make addr loc names callbacks
    t.view.site (t.tickets.get i)=physical addr loc names[i.val] := by
  let sites := names.toVector.map (physical addr loc)
  let support := callbacks++sites.toList
  let v := NativeSoftBodyGrowingSupport.view support
  have at_ : sites.get i=physical addr loc names[i.val] := Vector.getElem_map ..
  have mem : sites.get i∈sites.toList := List.getElem_mem (l:=sites.toList) (n:=i.val) (by simpa using i.isLt)
  obtain ⟨y,lifted⟩ := NativeSoftBodyGrowingSupport.contained support (sites.get i) (List.mem_append_right _ mem)
  have found : v.project (sites.get i)=some y := (v.project_exact _ _).mpr lifted
  let center := NativeSoftBodyFusedMaster.center (NativeWarmPaths.spine (NativeCutPatches.index v.tree))
  change v.site ((sites.map (fun x => (v.project x).getD center)).get i)=_
  have read : (sites.map (fun x => (v.project x).getD center)).get i=(v.project (sites.get i)).getD center :=
    Vector.getElem_map ..
  rw [read,found,Option.getD_some]
  exact lifted.trans at_

structure Body (n : Nat) (g : MarkTree.Tree ℝ) where
  global : Array (Fin n)
  plan : Plan global.size g

def build (slots : Handles A h) (tab : Rows n b) :=
  let callbacks := buckets ((slots.names.toList.filterMap id).filterMap (callback loc body))
  let keys := NativeSoftBodyLocalNumbers.pages tab
  Vector.ofFn fun j =>
    let xs := keys.get j
    (⟨xs,NativeSoftBodyGrowingDirectory.compile (make addr loc xs ((callbacks.get j).map Prod.snd))⟩ : Body n g)

theorem size (slots : Handles A h) (tab : Rows n b) (j : Fin b) :
    ((build addr loc body slots tab).get j).global.size=(tab.get j).length := by
  let keys := NativeSoftBodyLocalNumbers.pages tab
  have rows : ((build addr loc body slots tab).get j).global=keys.get j :=
    congrArg Body.global (Vector.getElem_ofFn j.isLt)
  rw [rows,show keys.get j=((tab.get j).map Prod.snd).toArray from Vector.getElem_map ..]
  simp

theorem total (slots : Handles A h) (tab : Rows n b) :
    ((List.finRange b).map (fun j => ((build addr loc body slots tab).get j).global.size)).sum=
      ((List.finRange b).map (fun j => (tab.get j).length)).sum := by
  simp only [size]

end UndirectedSSSP.NativeSoftBodyLocalTemplates

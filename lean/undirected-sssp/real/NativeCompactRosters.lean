import NativeSubscriptionVolume

/-! Construct the compact donor rosters of the actual occupied body/root
pairs. Their size is the number of physical role IDs in the grouping table,
including roles that share an old anchor. Their local vertices are exactly
the retained old anchors. -/

noncomputable section
namespace UndirectedSSSP.NativeCompactRosters

open scoped NNReal
open MarkTree (Site)
open NativeVirtualTree (View build)
open NativePassiveDeltas (leaves)
open NativeRootForest (Job)
open BodyRootVolume (RoleId Ticket Run)
open NativeSubscribedBanks (Board)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

structure Restriction (g : MarkTree.Tree ℝ) (n : Nat) (physical : Fin n → Site g) where
  view : View g
  localSite : Vector (Site view.tree) n
  back : ∀ i, view.site (localSite.get i)=physical i
  size_le : leaves view.tree≤n

private theorem leaf_count (g : MarkTree.Tree ℝ) : leaves g=OrderedCuts.rank.lpack g := by
  induction g with
  | vertex => rfl
  | join _ _ _ il ir => simp [leaves,OrderedCuts.rank.lpack,il,ir]

def restrict {g : MarkTree.Tree ℝ} (physical : Fin n → Site g) (occupied : 0<n) : Restriction g n physical := by
  let xs := (List.finRange n).map physical
  have mem (i : Fin n) : physical i∈xs := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  have nonempty : (build g xs).isSome := by
    have present := (NativeVirtualTree.build_exact g xs _).2 (mem ⟨0,occupied⟩)
    cases h : build g xs with
    | none => rw [h] at present; exact False.elim present
    | some => rfl
  let v := (build g xs).get nonempty
  have found : build g xs=some v := (Option.some_get nonempty).symm
  have projects (i : Fin n) : (v.project (physical i)).isSome := by
    obtain ⟨j,same,_⟩ := NativeVirtualTree.unique_site xs found _ (mem i)
    rw [←same,v.project_site]
    rfl
  let coords := Vector.ofFn (fun i => (v.project (physical i)).get (projects i))
  have back (i : Fin n) : v.site (coords.get i)=physical i := by
    have decoded : coords.get i=(v.project (physical i)).get (projects i) := Vector.getElem_ofFn i.isLt
    rw [decoded]
    exact (v.project_exact ..).mp (Option.some_get (projects i)).symm
  have bound := NativeVirtualTree.population_le g xs
  rw [found,NativeVirtualTree.population,Option.elim_some] at bound
  refine ⟨v,coords,back,?_⟩
  simpa only [leaf_count,xs,List.length_map,List.length_finRange] using bound

variable {A T V Id : Type*} {nv c nb r : Nat}
variable {graph : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V}

abbrev Part (nv c nb r : Nat) := Run (Ticket nv c nb r)

/-- A single global bucket pass partitions the occupied pairs by their assigned
native root. A root never scans the groups of another root. -/
def byRoot (parts : List (Part nv c nb r)) := BusinessIndex.bucketed (fun p : Part nv c nb r => some p.first.root) parts

theorem byRoot_exact (parts : List (Part nv c nb r)) (i : Fin r) :
    (byRoot parts).get i=parts.filter (fun p => decide (p.first.root=i)) := by
  simp [byRoot,BusinessIndex.bucketed_at]

def codes (decode : RoleId nv c → T) (p : Part nv c nb r) : Vector T p.members.length :=
  p.members.toArray.toVector.map (fun t => decode t.id)

def physical (decode : RoleId nv c → T) (j : Job A T) (p : Part nv c nb r) (i : Fin p.members.length) : Site j.tree :=
  j.location.address (j.location.ports.ticket ((codes decode p).get i))

def narrow (decode : RoleId nv c → T) (j : Job A T) (p : Part nv c nb r) :=
  restrict (physical decode j p) (by simp [Run.members])

def pending (compare : DecidableLE ℝ) (j : Job A T) (book : ClosedPhysicalRoot.Book A T) (t : T) : Option ℝ :=
  (NativePassiveDeltas.pendingEntry compare j.location.ports book.physical.bank (fun _ => (0 : Fin 1))
    (fun _ => NativeSchedule.lowerCut (j.opening book)) t).map Prod.snd

structure Active (g : MarkTree.Tree ℝ) where
  view : View g
  bank : Board g

def prepare (compare : DecidableLE ℝ) (j : Job A T) (oracle : NativeClockLCA.Index j.tree) (addresses : Array Nat)
    (decode : RoleId nv c → T) (book : ClosedPhysicalRoot.Book A T) (p : Part nv c nb r) : Active j.tree :=
  let names := codes decode p
  let small := restrict (fun i => j.location.address (j.location.ports.ticket (names.get i))) (by simp [Run.members])
  let bank := NativeSubscribedBanks.create compare oracle addresses small.view small.localSite.get
    (fun i => pending compare j book (names.get i))
  ⟨small.view,bank⟩

/-- Build every board from its own compact pair and its adjusted entry-bank
prices. The shared old RMQ and ordinal table are built once per root. -/
def setup (compare : DecidableLE ℝ) (decode : RoleId nv c → T) (j : Job A T) (book : ClosedPhysicalRoot.Book A T)
    (parts : List (Part nv c nb r)) : Vector (Active j.tree) parts.length :=
  let oracle := NativeClockLCA.prepare j.tree
  let directory := NativeReceiptDispatch.directory (NativeCutPatches.index j.tree)
  parts.toArray.toVector.map (prepare compare j oracle directory decode book)

def views (decode : RoleId nv c → T) (j : Job A T) (parts : List (Part nv c nb r)) (i : Fin parts.length) :=
  (narrow decode j (parts.get i)).view

theorem prepared (compare : DecidableLE ℝ) (decode : RoleId nv c → T) (j : Job A T) (book : ClosedPhysicalRoot.Book A T)
    (parts : List (Part nv c nb r)) (i : Fin parts.length) :
    let a := (setup compare decode j book parts).get i
    a.view=views decode j parts i ∧ a.bank.tree=a.view.tree ∧ a.bank.tickets=(parts.get i).members.length ∧ a.bank.state.probes=0 := by
  let oracle := NativeClockLCA.prepare j.tree
  let dir := NativeReceiptDispatch.directory (NativeCutPatches.index j.tree)
  have hit : (setup compare decode j book parts).get i=prepare compare j oracle dir decode book (parts.get i) := by
    simp [setup,Vector.get,oracle,dir]
    rfl
  rw [hit]
  exact ⟨rfl,rfl,rfl,NativeSubscribedBanks.create_empty ..⟩

theorem view_size (decode : RoleId nv c → T) (j : Job A T) (parts : List (Part nv c nb r)) (i : Fin parts.length) :
    leaves (views decode j parts i).tree≤(parts.get i).members.length := (narrow decode j _).size_le

theorem same_site (decode : RoleId nv c → T) (j : Job A T) (p : Part nv c nb r) (i : Fin p.members.length) :
    (narrow decode j p).view.site ((narrow decode j p).localSite.get i)=physical decode j p i :=
  (narrow decode j p).back i

end UndirectedSSSP.NativeCompactRosters

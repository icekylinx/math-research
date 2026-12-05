import NativeSoftBodyFusedIntake

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyPhysicalMasterSize
open NativeSoftBodyFusedDonor (State Good Synced)
open NativeOwnerLedger (members)
open NativeCohortGrowth (hist)
open HandledHeap (Site liveSet)

def groups (s : State n m) (parent : Nat) :=
  (liveSet s.master.master.forest).filter (fun i => (s.world.donors.bins.get i).parent=parent)

theorem ticket (s : State n m) (ok : Good s) (synced : Synced s) (id : Nat) (i : Site m) (on : i∈groups s id) :
    ∃x,s.world.donors.position.get x=some i ∧ (s.world.routes.get x).ready=false ∧ (s.world.routes.get x).owner=id := by
  obtain ⟨live,parent⟩ := Finset.mem_filter.mp on
  have active : s.master.master.forest.live.get i=true := (Finset.mem_filter.mp live).2
  obtain ⟨v,key⟩ := (ok.master.valid.heap.keyLive i).mp active
  rw [ok.master.agrees] at key
  obtain ⟨e,slot,_⟩ := Option.map_eq_some_iff.mp key
  obtain ⟨x,donor⟩ := (synced i e slot).1
  have under : x∈liveSet (s.world.donors.bins.get i).donor.forest :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,((ok.world.bank.local_ i).valid.keyLive x).mpr ⟨_,donor⟩⟩
  have position := (ok.world.bank.position i x).mp under
  obtain ⟨pending,which⟩ := ok.world.bank.owned i x position
  exact ⟨x,position,pending,which.trans parent⟩

theorem counted (s : State n m) (ok : Good s) (synced : Synced s) (id : Nat) :
    (groups s id).card≤NativeOwnerCounts.lookup s.world.counts id := by
  let seen := groups s id
  by_cases empty : seen=∅
  · change seen.card≤_;simp [empty]
  obtain ⟨i,has⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨x,_,pending,belongs⟩ := ticket s ok synced id i has
  obtain ⟨path,names⟩ := ok.world.names.paths
  let pool := members Finset.univ (hist s.world.routes) (path id)
  have atX : hist s.world.routes x=path id := (names x (Finset.mem_univ x) pending).2.trans (congrArg path belongs)
  have count := ok.world.counts.read x (Finset.mem_univ x) pending
  rw [belongs,atX] at count
  have total : NativeOwnerCounts.lookup s.world.counts id=pool.card := by simp only [NativeOwnerCounts.lookup,count,Option.getD_some,pool]
  rw [total]
  let pos := s.world.donors.position.get
  have fill : seen.image some⊆pool.image pos := by
    intro key stored
    obtain ⟨j,in_,rfl⟩ := Finset.mem_image.mp stored
    obtain ⟨y,where_,live,at_⟩ := ticket s ok synced id j in_
    have history : hist s.world.routes y=path id := (names y (Finset.mem_univ y) live).2.trans (congrArg path at_)
    exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [history]⟩,where_⟩
  calc
    seen.card = (seen.image some).card := (Finset.card_image_of_injective seen (fun _ _ => Option.some.inj)).symm
    _ ≤ (pool.image pos).card := Finset.card_le_card fill
    _ ≤ pool.card := Finset.card_image_le

end UndirectedSSSP.NativeSoftBodyPhysicalMasterSize

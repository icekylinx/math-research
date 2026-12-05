import NativeOrdinaryWorldFunding
import NativeOrdinaryDistributedProbeLedger

/-! Bound all physical exterior mailbox deposits from the real ordered
execution. Credit for a retired packet child is consumed permanently,
including deposits from its retiring visit. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryDistributedDeliveries
open scoped NNReal BigOperators
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeOrdinaryDistributedSweep (Shared Memo Cache)
open NativeOrdinaryWorldFunding (unused pending Funds)
open NativeOrdinaryWorldSweep (Acc)
open NativeOrdinaryDistributedAgenda (Runtime)
set_option quotPrecheck false
set_option maxHeartbeats 450000
variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P)
local notation "C" => Fin (r.2.tail.length+1)
local notation "H" => NativeBranchPieceAccess.height P r.1
local notation "d" => NativeOrdinaryDistributedSweep.driver P r saved
local notation "op" => NativeOrdinaryDistributedSweep.compile P r saved

def allowance (i : C) := (NativeOrdinaryExteriorRows.entries P r i).length
def remaining (v : Memo P r saved) := allowance P r v.1-v.2.issued
local notation "quota" => allowance P r
local notation "spare" => remaining P r saved

theorem funded (j : Nat) : Funds (d j) Shared.delivered quota spare := by
  constructor
  · intros;rfl
  · intro p
    change quota p.index-((NativeOrdinaryOnlineService.direct (NativeOrdinaryCallbackRuntime.install P r saved)
      p.index).openAt p.key).issued≤quota p.index
    exact Nat.sub_le _ _
  · intro i mem world
    let task := NativeOrdinaryCallbackRuntime.install P r saved mem.1
    let out := task.call j mem.2 world.mail
    have pay := NativeOrdinaryCallbackRuntime.charged P r saved mem.1 j mem.2 world.mail
    change out.1.issued=mem.2.issued+out.2.2.length ∧ out.1.issued≤quota mem.1 at pay
    let raw := (NativeOrdinaryOnlineService.direct (NativeOrdinaryCallbackRuntime.install P r saved) mem.1).call j mem.2 world.mail
    let keep := if raw.1.resident.cache.isSome then some (⟨mem.1,raw.1⟩ : Memo P r saved) else none
    have sent : ((d j).visit i mem world).1.delivered=world.delivered+raw.2.2.length := rfl
    have cached : ((d j).visit i mem world).2=keep := rfl
    have actual : raw=out := by dsimp only [raw,out,task];rw [NativeOrdinaryOnlineService.direct_at]
    change ((d j).visit i mem world).1.delivered+(((d j).visit i mem world).2.map spare).getD 0≤world.delivered+spare mem
    rw [sent,cached]
    change (world.delivered+raw.2.2.length)+(keep.map spare).getD 0≤world.delivered+(quota mem.1-mem.2.issued)
    dsimp only [keep];rw [actual];split
    · change _+(quota mem.1-out.1.issued)≤_
      omega
    · change _+0≤_
      omega

def credit (st : Cache P r saved) := unused quota st.opened+pending spare st.items

theorem tick (j : Nat) (before : Cache P r saved) (world : Shared P) :
    let out := (op).tick j before world
    out.2.delivered+credit P r saved out.1≤world.delivered+credit P r saved before := by
  let start : Acc (Shared P) (Memo P r saved) H r.2.tail.length := ⟨world,before.opened,[],0,0,0,0⟩
  let after := NativeOrdinaryWorldSweep.sweep (d j) before.items start
  have money := NativeOrdinaryWorldFunding.swept (d j) Shared.delivered quota spare
    (NativeOrdinaryDistributedProbeLedger.valid P r saved j) (funded P r saved j) before.items start
  change (after.state.delivered+unused quota after.opened+pending spare after.reverse)≤
    (world.delivered+unused quota before.opened+0)+pending spare before.items at money
  change after.state.delivered+(unused quota after.opened+pending spare after.reverse.reverse)≤_
  have kept : pending spare after.reverse.reverse=pending spare after.reverse := by
    simp [pending,List.map_reverse,List.sum_reverse]
  rw [kept]
  change _≤world.delivered+(unused quota before.opened+pending spare before.items)
  omega

local notation "I" => Fin (rows P).length
local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "at_" => NativeOrdinaryDistributedAgenda.entry P
local notation "registered" => NativeOrdinaryDistributedAgenda.registered P
local notation "plans" => NativeOrdinaryDistributedAgenda.plans P
local notation "offsets" => NativeOrdinaryDistributedAgenda.offsets P

def total (st : Runtime P) := st.shared.delivered+∑k : I,credit P (at_ k) (registered k) (st.caches.read k)

theorem visit (a : A) (t : Nat) (st : Runtime P) :
    total P (NativeOrdinaryDistributedAgenda.visit P plans offsets a t st)≤total P st := by
  unfold NativeOrdinaryDistributedAgenda.visit
  split
  · rename_i yes
    let k : I := ⟨t,yes⟩
    let j := a.val-(offsets).get k
    let account := fun (s : Runtime P) (i : I) => credit P (at_ i) (registered i) (s.caches.read i)
    let out := ((plans).read k).tick j (st.caches.read k) st.shared
    let fresh : Runtime P := ⟨out.2,st.caches.write k out.1⟩
    have installed : (plans).read k=NativeOrdinaryDistributedSweep.compile P (at_ k) (registered k) :=
      NativeOrdinaryWorldBanks.prepared _ k
    have updated : account fresh k=credit P (at_ k) (registered k) out.1 := by
      dsimp only [account,fresh];rw [NativeOrdinaryWorldBanks.written]
    have same := Finset.sum_congr (s₁:=Finset.univ.erase k) (s₂:=Finset.univ.erase k) rfl
      (f:=account fresh) (g:=account st) (fun i mem => by
        dsimp only [account,fresh]
        rw [NativeOrdinaryWorldBanks.other _ k i _ (Ne.symm (Finset.mem_erase.mp mem).1)])
    have here : out.2.delivered+account fresh k≤st.shared.delivered+account st k := by
      rw [updated];dsimp only [out];rw [installed];exact tick P (at_ k) (registered k) j _ _
    change out.2.delivered+(∑i,account fresh i)≤st.shared.delivered+∑i,account st i
    rw [←Finset.sum_erase_add _ (account fresh) (Finset.mem_univ k),
      ←Finset.sum_erase_add _ (account st) (Finset.mem_univ k),same]
    let rest := (Finset.univ.erase k).sum (account st)
    change out.2.delivered+(rest+account fresh k)≤st.shared.delivered+(rest+account st k)
    calc _ = rest+(out.2.delivered+account fresh k) := by ac_rfl
         _ ≤ rest+(st.shared.delivered+account st k) := Nat.add_le_add_left here _
         _ = _ := by ac_rfl
  · exact le_rfl

theorem issued : (NativeOrdinaryDistributedAgenda.run P).shared.delivered≤8*m := by
  let initial := NativeOrdinaryDistributedAgenda.initial P plans
  have order (xs : List (A×Nat)) (s : Runtime P) :
      total P (xs.foldl (fun old z => NativeOrdinaryDistributedAgenda.visit P plans offsets z.1 z.2 old) s)≤total P s := by
    induction xs generalizing s with
    | nil => exact le_rfl
    | cons z xs ih => exact (ih _).trans (visit P _ _ _)
  have bound : total P (NativeOrdinaryDistributedAgenda.run P)≤total P initial := by
    unfold NativeOrdinaryDistributedAgenda.run;rw [NativeOrdinaryTicketDispatch.fold];exact order _ _
  have funds (i : I) : credit P (at_ i) (registered i) (initial.caches.read i)=NativeOrdinaryExteriorRowWork.expense P (at_ i) := by
    have read : initial.caches.read i=((plans).read i).fresh := NativeOrdinaryWorldBanks.prepared _ i
    have installed : (plans).read i=NativeOrdinaryDistributedSweep.compile P (at_ i) (registered i) :=
      NativeOrdinaryWorldBanks.prepared _ i
    rw [read,installed]
    change unused (allowance P (at_ i)) (Vector.replicate ((at_ i).2.tail.length+1) false)+0=_
    unfold unused
    simp only [show ∀j : Fin ((at_ i).2.tail.length+1),(Vector.replicate ((at_ i).2.tail.length+1) false).get j=false from
      fun j => Vector.getElem_replicate j.isLt,Bool.false_eq_true,ite_false,Nat.add_zero]
    rfl
  have initialPaid : total P initial≤8*m := by
    change 0+(∑i : I,credit P (at_ i) (registered i) (initial.caches.read i))≤_
    simp only [funds,Nat.zero_add]
    let price := NativeOrdinaryExteriorRowWork.expense P
    let measure := fun i : I => price ((rows P).get i)
    have all : ((List.finRange (rows P).length).map measure).sum=∑i,measure i := by
      rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
    change (∑i,measure i)≤_
    rw [←all,List.finRange,List.map_ofFn]
    change (List.ofFn measure).sum≤8*m
    rw [show List.ofFn measure=(rows P).map price from List.ofFn_getElem_eq_map (rows P) price]
    exact NativeOrdinaryExteriorRowWork.volume P
  exact (Nat.le_add_right _ _).trans (bound.trans initialPaid)

end UndirectedSSSP.NativeOrdinaryDistributedDeliveries

import NativeSoftBodyNestedMoves
import NativeSoftBodyGrowingInput

/-! A late global price reads the ticket's current owner before choosing a
heap. Descended tickets use their stored child separator. A root-center
ticket occupies the physical terminal donor and is registered for root
expiry on its first visit. A terminal route is notified immediately. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyOwnerOffers
open NativeSoftBodyGrowingInput (State Result)
open NativeSoftBodyGrowingDelivery (Shared note)
open NativeSoftBodyFusedRoster (Directory)
open NativeSoftBodyFusedOccurrence (At)
open NativeSoftBodyChildInbox (Item)
open NativeDonorBank (set)
variable (owner : Fin n→Option (Fin b)) (compare : DecidableLE ℝ) (src : NativeSoftBodyEulerQueries.Index)
variable (owners : Array Nat) (page : NativeSoftBodyWarmProgram.Page room)
variable {g : MarkTree.Tree ℝ} {v : NativeVirtualTree.View g} {p : NativeWarmPaths.Spine v.tree}
variable {physical : NativeColdGeometry.View A none g}
variable (dir : Directory n p.width) (cur : WarmCursor.Cursor) (a : At v p physical)

def edit (s : State n m b) (w : Shared n m b) : State n m b :=
  {s with bank:={s.bank with shared:=w,work:=s.bank.work+1}}

def park (w : Shared n m b) (id slot : Nat) (x : Fin n) (z : ℝ) : Shared n m b :=
  {w with children:={w.children with rack:=NativeSoftBodyChildCells.put w.children.rack id slot x z}}

def center (w : Shared n m b) (x : Fin n) (z : ℝ) : Shared n m b :=
  let c := w.children
  let slot := NativeSoftBodyChildCells.slot c.rootTip none
  match c.queues[0]? with
  | none => {w with children:=NativeSoftBodyChildInbox.reject c x z}
  | some q =>
    let item : Item n := ⟨x,z,c.rootTip,none⟩
    let first := {c with position:=set c.position x (some slot),queues:=c.queues.setIfInBounds 0 (item::q)}
    park {w with children:=first} 0 slot x z

def offer (s : State n p.width b) (x : Fin n) (z : ℝ) : Result n p.width b :=
  let w := s.bank.shared
  let r := w.owners.routes.get x
  let ready := fun held => (⟨edit s held,none⟩ : Result n p.width b)
  let lost := fun _ : Unit => (⟨edit s w,some (x,z)⟩ : Result n p.width b)
  let fine := NativeSoftBodyLiveTransfer.Test.admits compare src dir.donor.slots (NativeSoftBodyGrowingAt.frame owners a)
  if r.ready then ready {w with carry:=note owner w.carry x}
  else match w.children.position.get x with
    | some slot => ready (NativeSoftBodyNestedMoves.drain owner fine (park w r.owner slot x z))
    | none =>
      if r.owner=0 then
        if (dir.membership.get x).isNone then
          match w.children.paths.get x with
          | [] => ready (center w x z)
          | _::_ => lost ()
        else NativeSoftBodyGrowingInput.offer owner compare src owners page dir cur a s x z
      else lost ()

theorem child (s : State n p.width b) (x : Fin n) (z : ℝ) (slot : Nat)
    (live : (s.bank.shared.owners.routes.get x).ready=false) (located : s.bank.shared.children.position.get x=some slot) :
    let out := offer owner compare src owners page dir cur a s x z
    out.unplaced=none ∧ out.state.bank.master=s.bank.master ∧ out.state.cold=s.cold ∧
    out.state.bank.shared=NativeSoftBodyNestedMoves.drain owner
      (NativeSoftBodyLiveTransfer.Test.admits compare src dir.donor.slots (NativeSoftBodyGrowingAt.frame owners a))
      (park s.bank.shared (s.bank.shared.owners.routes.get x).owner slot x z) := by
  simp [offer,edit,live,located]

theorem unmapped (s : State n p.width b) (x : Fin n) (z : ℝ)
    (live : (s.bank.shared.owners.routes.get x).ready=false) (lost : s.bank.shared.children.position.get x=none)
    (below : (s.bank.shared.owners.routes.get x).owner≠0) :
    (offer owner compare src owners page dir cur a s x z).unplaced=some (x,z) := by
  simp [offer,live,lost,below]

end UndirectedSSSP.NativeSoftBodyOwnerOffers

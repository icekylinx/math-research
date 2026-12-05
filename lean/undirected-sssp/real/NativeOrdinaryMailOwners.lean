import NativeOrdinaryPacketSeparation
import NativeOrdinaryMailAgenda

/-! Recover the destination packet and its local slot from the actual atom
of a mailbox callback. The proof uses the canonical physical representatives. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryMailOwners
open NativeSmallBranchInput (Input)
open NativeBranchDispatch (atom)
open NativeOrdinaryDistributedAgenda (entry registered)
open NativeBranchPieceCalendars (rows)
set_option quotPrecheck false
set_option maxHeartbeats 1400000
variable {n m h : Nat} (P : Input n m h)
local notation "I" => Fin (rows P).length
local notation "C" => fun (k : I) => Fin ((entry P k).2.tail.length+1)
local notation "rep" => fun (k : I) (i : C k) => (NativeBranchPieceChildren.anchors P (entry P k)).get i

private theorem resident (k : I) (i : C k) : rep k i∈(entry P k).2.sites :=
  List.get_mem (entry P k).2.sites ⟨i.val,i.isLt⟩

theorem packet (k l : I) (i : C k) (v : C l) (same : atom P (rep k i)=atom P (rep l v)) : k=l := by
  obtain ⟨left,tag,_⟩ := (NativeBranchPieceCalendars.members P (registered P k) _).mp (resident P k i)
  obtain ⟨right,tag',_⟩ := (NativeBranchPieceCalendars.members P (registered P l) _).mp (resident P l v)
  have names : rep k i=rep l v := left.symm.trans ((congrArg _ same).trans right)
  apply NativeOrdinaryPacketSeparation.determined P k l
  rw [←tag,←tag',names]

theorem child (k : I) (i v : C k) (same : atom P (rep k i)=atom P (rep k v)) : i=v := by
  obtain ⟨left,_,_⟩ := (NativeBranchPieceCalendars.members P (registered P k) _).mp (resident P k i)
  obtain ⟨right,_,_⟩ := (NativeBranchPieceCalendars.members P (registered P k) _).mp (resident P k v)
  have names : rep k i=rep k v := left.symm.trans ((congrArg _ same).trans right)
  let range_ := NativeBranchPieceAccess.region P (entry P k).1
  let dir := NativeBranchPieceAccess.directory P (entry P k)
  have located (t : C k) : dir.bounds.get t=range_ (rep k t) := Vector.getElem_map _ t.isLt
  apply (NativeOrdinaryPieceGeometry.ordered P (entry P k) (registered P k)).injective
  change (dir.bounds.get i).first.val=(dir.bounds.get v).first.val
  rw [located,located,names]

end UndirectedSSSP.NativeOrdinaryMailOwners

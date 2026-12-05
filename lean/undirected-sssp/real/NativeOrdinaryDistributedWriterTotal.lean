import NativeOrdinaryDistributedWriterWork
import NativeOrdinaryExteriorRowWork

/-! The actual shared SCC execution bounds all interior writer tests and
row outputs over every ordinary atom, including final callbacks. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryDistributedWriterTotal
open scoped BigOperators
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (rows)
open NativeOrdinaryDistributedAgenda (Runtime entry registered plans offsets)
open NativeOrdinaryDistributedWriterWork (debits credit extent quota)
variable {n m h : Nat} (P : Input n m h)
set_option quotPrecheck false
set_option maxHeartbeats 500000
local notation "I" => Fin (rows P).length
local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "visit_" => NativeOrdinaryDistributedAgenda.visit P (plans P) (offsets P)
local notation "initial_" => NativeOrdinaryDistributedAgenda.initial P (plans P)

def stock (s : Runtime P) := ∑k : I,credit P (entry P k) (registered P k) (s.caches.read k)

def charge (a : A) (slot : Nat) (s : Runtime P) := if room : slot<(rows P).length then
  let k : I := ⟨slot,room⟩
  debits P (entry P k) (registered P k) (a.val-(offsets P).get k) (s.caches.read k) s.shared else 0

theorem ticket (a : A) (slot : Nat) (s : Runtime P) :
    charge P a slot s+stock P (visit_ a slot s)≤stock P s := by
  unfold NativeOrdinaryDistributedAgenda.visit charge
  split
  · rename_i ok
    let k : I := ⟨slot,ok⟩
    let j := a.val-(offsets P).get k
    let out := ((plans P).read k).tick j (s.caches.read k) s.shared
    let next : Runtime P := ⟨out.2,s.caches.write k out.1⟩
    let account := fun (st : Runtime P) (i : I) => credit P (entry P i) (registered P i) (st.caches.read i)
    let spent := debits P (entry P k) (registered P k) j (s.caches.read k) s.shared
    have same := Finset.sum_congr (s₁:=Finset.univ.erase k) (s₂:=Finset.univ.erase k) rfl (f:=account next) (g:=account s)
      (fun x mem => by dsimp only [account,next];rw [NativeOrdinaryWorldBanks.other _ k x _ (Ne.symm (Finset.mem_erase.mp mem).1)])
    have built : (plans P).read k=NativeOrdinaryDistributedSweep.compile P (entry P k) (registered P k) := NativeOrdinaryWorldBanks.prepared _ k
    have part : spent+account next k≤account s k := by
      dsimp only [account,next];rw [NativeOrdinaryWorldBanks.written]
      dsimp only [out];rw [built]
      exact NativeOrdinaryDistributedWriterWork.tick P (entry P k) (registered P k) j (s.caches.read k) s.shared
    change spent+(∑x,account next x)≤∑x,account s x
    let others := (Finset.univ.erase k).sum (account s)
    calc
      _ = spent+((Finset.univ.erase k).sum (account next)+account next k) :=
        congrArg (spent+·) (Finset.sum_erase_add _ (account next) (Finset.mem_univ k)).symm
      _ = others+(spent+account next k) := by rw [same];exact Nat.add_left_comm ..
      _ ≤ others+account s k := Nat.add_le_add_left part others
      _ = _ := Finset.sum_erase_add _ (account s) (Finset.mem_univ k)
  · simp

/-- Replay only the observed work counter differences at the actual successive
states, in the same order as the production SCC dispatcher. -/
def measured : List (A×Nat)→Runtime P→Nat
  | [],_ => 0
  | q::qs,s => charge P q.1 q.2 s+measured qs (visit_ q.1 q.2 s)

theorem prefix_ (xs : List (A×Nat)) (s : Runtime P) :
    measured P xs s+stock P (xs.foldl (fun st z => visit_ z.1 z.2 st) s)≤stock P s := by
  induction xs generalizing s with
  | nil => simp [measured]
  | cons a xs ih =>
    have first := ticket P a.1 a.2 s
    have rest := ih (visit_ a.1 a.2 s)
    simp only [measured,List.foldl_cons]
    omega

theorem start : stock P initial_≤24*m+12*n := by
  let funds := fun r : NativeBranchPieceCalendars.Packet P => ∑i : Fin (r.2.tail.length+1),quota P r i
  have each (k : I) : credit P (entry P k) (registered P k) ((initial_).caches.read k)=funds (entry P k) := by
    have fresh : (initial_).caches.read k=((plans P).read k).fresh := NativeOrdinaryWorldBanks.prepared _ k
    have built : (plans P).read k=NativeOrdinaryDistributedSweep.compile P (entry P k) (registered P k) := NativeOrdinaryWorldBanks.prepared _ k
    rw [fresh,built]
    change NativeOrdinaryWorldFunding.unused (quota P (entry P k)) (Vector.replicate _ false)+0=_
    simp [NativeOrdinaryWorldFunding.unused,funds]
  have evaluate : stock P initial_=((rows P).map funds).sum := by
    unfold stock;rw [Finset.sum_congr rfl (fun k _ => each k)]
    let g := fun k : I => funds (entry P k)
    have listEq : ((List.finRange _).map g).sum=∑k,g k := by
      rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
    rw [←listEq,List.finRange,List.map_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map (rows P) funds)
  have all_ : ((rows P).map funds).sum≤∑a,extent P a := NativeOrdinaryExteriorRowWork.owned_budget P (extent P)
  have eachEdge (a : NativeBranchDispatch.Atom P) : (NativeBranchLightGraph.ids P a).length≤NativeBranchAtomPrograms.edges P a := by
    apply (List.length_filter_le ..).trans_eq
    exact List.length_finRange
  have edges := (Finset.sum_le_sum (fun a _ => eachEdge a)).trans (NativeInducedParts.mass P.edges (NativeBranchDispatch.flags P))
  have vertices : (∑a,NativeBranchAtomPrograms.vertices P a)≤n :=
    (NativeGroupedSlots.bucket_mass (fun x => some (NativeBranchDispatch.atom P x)) (List.finRange n)).trans_eq List.length_finRange
  rw [evaluate]
  refine all_.trans ?_
  simp only [extent,←Finset.mul_sum,Finset.sum_add_distrib]
  exact (Nat.mul_le_mul_left 3 (Nat.add_le_add (Nat.mul_le_mul_left 8 edges) (Nat.mul_le_mul_left 4 vertices))).trans_eq (by omega)

theorem total : measured P (NativeOrdinaryTicketDispatch.stream P) initial_≤24*m+12*n := by
  have bound := prefix_ P (NativeOrdinaryTicketDispatch.stream P) initial_
  exact (Nat.le_add_right ..).trans (bound.trans (start P))

end UndirectedSSSP.NativeOrdinaryDistributedWriterTotal

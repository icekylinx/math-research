import NativeOrdinaryOutputSweep

/-! One real SCC run with the original-vertex output vector carried through
every packet and callback. Erasing that vector returns exactly the published
distributed machine, including its mail, counters and dependent cache pages. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryOutputAgenda
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (rows)
open NativeOrdinaryDistributedSweep (Shared PacketCode)
open NativeOrdinaryDistributedAgenda (entry registered Machine Cache offsets)
open NativeOrdinaryWorldBanks (Pages pages)
open NativeOrdinaryOriginalBook (Book)
set_option quotPrecheck false
set_option maxHeartbeats 650000
variable {n m h : Nat} (P : Input n m h)
local notation "K" => (rows P).length
local notation "I" => Fin K
local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "W" => Shared P×Book P
abbrev Runtime := Machine W (Pages (Cache P))

def erase (s : Runtime P) : NativeOrdinaryDistributedAgenda.Runtime P := ⟨s.shared.1,s.caches⟩

def plans : Pages (fun k : I => PacketCode (Cache P k) W) :=
  pages (fun k : I => NativeOrdinaryOutputSweep.compile P (entry P k) (registered P k))

def initial (code : Pages (fun k : I => PacketCode (Cache P k) W)) : Runtime P :=
  ⟨(NativeOrdinaryDistributedSweep.boot P,NativeOrdinaryOriginalBook.initial P),pages (fun k => (code.read k).fresh)⟩

def visit (code : Pages (fun k : I => PacketCode (Cache P k) W)) (begins : Vector Nat K)
    (a : A) (slot : Nat) (s : Runtime P) : Runtime P :=
  if active : slot<K then
    let k : I := ⟨slot,active⟩
    let j := a.val-begins.get k
    let out := (code.read k).tick j (s.caches.read k) s.shared
    ⟨out.2,s.caches.write k out.1⟩
  else s

def run : Runtime P :=
  let code := plans P
  NativeOrdinaryTicketDispatch.run P (visit P code (offsets P)) (initial P code)

local notation "oldplan" => NativeOrdinaryDistributedAgenda.plans P
local notation "oldinit" => NativeOrdinaryDistributedAgenda.initial P oldplan
local notation "oldtick" => NativeOrdinaryDistributedAgenda.visit P oldplan (offsets P)
local notation "tick" => visit P (plans P) (offsets P)

theorem initial_eq : erase P (initial P (plans P))=oldinit := by
  have eq : (fun k : I => ((plans P).read k).fresh)=(fun k : I => ((oldplan).read k).fresh) := by
    funext k
    have a : (plans P).read k=NativeOrdinaryOutputSweep.compile P (entry P k) (registered P k) := NativeOrdinaryWorldBanks.prepared _ k
    have b : (oldplan).read k=NativeOrdinaryDistributedSweep.compile P (entry P k) (registered P k) := NativeOrdinaryWorldBanks.prepared _ k
    simp only [a,b]
    rfl
  exact congrArg (fun make => (⟨NativeOrdinaryDistributedSweep.boot P,pages make⟩ : NativeOrdinaryDistributedAgenda.Runtime P)) eq

theorem visit_eq (a : A) (slot : Nat) (s : Runtime P) :
    erase P (tick a slot s)=oldtick a slot (erase P s) := by
  by_cases inside : slot<K
  · let k : I := ⟨slot,inside⟩
    let j := a.val-(offsets P).get k
    let out := ((plans P).read k).tick j (s.caches.read k) s.shared
    let old := ((oldplan).read k).tick j (s.caches.read k) s.shared.1
    have line : (out.1,out.2.1)=old := by
      have l : (plans P).read k=NativeOrdinaryOutputSweep.compile P (entry P k) (registered P k) := NativeOrdinaryWorldBanks.prepared _ k
      have r : (oldplan).read k=NativeOrdinaryDistributedSweep.compile P (entry P k) (registered P k) := NativeOrdinaryWorldBanks.prepared _ k
      dsimp only [out,old]
      rw [l,r]
      exact NativeOrdinaryOutputSweep.tick P (entry P k) (registered P k) j (s.caches.read k) s.shared
    unfold visit NativeOrdinaryDistributedAgenda.visit
    rw [dite_eq_left inside,dite_eq_left inside]
    exact congrArg₂ Machine.mk (congrArg Prod.snd line) (congrArg (s.caches.write k) (congrArg Prod.fst line))
  · simp only [visit,NativeOrdinaryDistributedAgenda.visit,dite_eq_right inside]

theorem physical : erase P (run P)=NativeOrdinaryDistributedAgenda.run P := by
  have fold (xs : List (A×Nat)) (s : Runtime P) :
      erase P (xs.foldl (fun t z => tick z.1 z.2 t) s)=
        xs.foldl (fun t z => oldtick z.1 z.2 t) (erase P s) := by
    induction xs generalizing s with
    | nil => rfl
    | cons z xs ih => exact (ih (tick z.1 z.2 s)).trans (congrArg (xs.foldl (fun t e => oldtick e.1 e.2 t)) (visit_eq P z.1 z.2 s))
  unfold run NativeOrdinaryDistributedAgenda.run
  rw [NativeOrdinaryTicketDispatch.fold,NativeOrdinaryTicketDispatch.fold,fold,initial_eq]

def labels := (run P).shared.2.labels

theorem brackets (x : Fin n) :
    NativeBranchDispatch.distance P x≤(labels P).get x ∧ (labels P).get x≤NativeSmallBranchMetrics.length P x :=
  ⟨NativeOrdinaryOriginalBook.lower P (run P).shared.2 x,(run P).shared.2.upper x⟩

theorem attained (x : Fin n) : OriginalOutput.OriginalWalk (OriginalSSSP.Graph P.edges) P.source x ((labels P).get x) :=
  (run P).shared.2.reached x

theorem terminal (x : Fin n) (silent : NativeSmallBranchMetrics.radius P x=0) : (labels P).get x=0 :=
  NativeOrdinaryOriginalBook.zero P (run P).shared.2 x silent

end UndirectedSSSP.NativeOrdinaryOutputAgenda

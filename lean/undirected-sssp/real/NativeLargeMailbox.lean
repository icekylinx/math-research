import NativeLargeResident

/-! A single address-indexed receive bank joins nested large-shell residents. Reading one child clears only its actual incoming envelopes. The occupancy equation accounts for each written and consumed row. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeMailbox
open scoped NNReal BigOperators
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeLargePivots (Stage)
open NativeLargeSubatoms (Node state)
open NativeLargeSubatomGraph (block graph connected)
open NativeLargeServiceCaps (gate ceiling)
open NativeLargeServiceLedger (Clock)
open NativeLargeExteriorReceipts (Deposit)
open NativeOrdinaryWorldBanks (Pages pages)
open NativeClockMachine (Frame)
open NativeOrdinaryService (Receipt)
set_option quotPrecheck false
set_option maxHeartbeats 800000
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)
variable (out : NativeSmallBranchInput.Result (NativeAuxiliaryForest.input p pos))
local notation "roots" => Fin (4*n)
local notation "boss" => fun d : Deposit es s => NativeLargeInternalRows.owner p pos out (NativeWideBlocks.index d.head)

abbrev Bank := Pages (fun k : roots => List {d : Deposit es s // boss d=k})
local notation "B" => Bank p pos out

def empty : B := pages (fun _ => [])
def count (b : B) := ∑k : roots,(b.read k).length

def put : Deposit es s→B→B :=
  let locate := NativeLargeInternalRows.owner p pos out
  fun d b =>
    let k := locate (NativeWideBlocks.index d.head)
    b.write k (⟨d,rfl⟩::b.read k)

theorem enqueued (d : Deposit es s) (b : B) : count p pos out (put p pos out d b)=count p pos out b+1 := by
  let k := boss d
  have each (i : roots) : ((put p pos out d b).read i).length=(b.read i).length+(if i=k then 1 else 0) := by
    by_cases same : k=i
    · subst i
      simp [put,NativeOrdinaryWorldBanks.written,k]
    · rw [show (put p pos out d b).read i=b.read i from NativeOrdinaryWorldBanks.other _ _ _ _ same]
      simp [Ne.symm same]
  calc _ = ∑i : roots,((b.read i).length+(if i=k then 1 else 0)) := Finset.sum_congr rfl (fun i _ => each i)
       _ = _ := by simp [Finset.sum_add_distrib,count]

def post (ds : List (Deposit es s)) (b : B) : B := ds.foldl (fun st z => put p pos out z st) b

theorem posted (ds : List (Deposit es s)) (b : B) : count p pos out (post p pos out ds b)=count p pos out b+ds.length := by
  induction ds generalizing b with
  | nil => simp [post]
  | cons a ds ih =>
    change count p pos out (post p pos out ds (put p pos out a b))=_
    rw [ih,enqueued,List.length_cons]
    omega

theorem cleared (r : roots) (b : B) : count p pos out (b.write r [])+(b.read r).length=count p pos out b := by
  have each (i : roots) : (b.read i).length=((b.write r []).read i).length+(if i=r then (b.read r).length else 0) := by
    by_cases same : r=i
    · subst i;simp [NativeOrdinaryWorldBanks.written]
    · rw [NativeOrdinaryWorldBanks.other _ _ _ _ same];simp [Ne.symm same]
  symm
  calc _ = ∑i : roots,(((b.write r []).read i).length+(if i=r then (b.read r).length else 0)) :=
         Finset.sum_congr rfl (fun i _ => each i)
       _ = _ := by simp [Finset.sum_add_distrib,count]

variable {r : roots} {t : Node n m} (stored : (state p pos out).trees.get r=some t)
variable (C : Nat) (positive : 0<C)
local notation "part" => block p pos out stored
local notation "edges" => graph p pos out stored
local notation "con" => connected p pos out stored
local notation "start" => (⟨0,(part).positive⟩ : Fin (part).size)
variable (clock : Clock (gate p pos out stored) (ceiling edges))
local notation "point" => NativeLargeServiceLedger.originalSite p pos out stored ∘ (NativeSubatomPositiveRoutes.anchors edges con start j).site
local notation "R" => NativeLargeResident.Resident p pos out stored C positive clock
local notation "Rec" => Receipt (OriginalSSSP.Graph es) s point
local notation "installed" => NativeLargeResident.install p pos out stored C positive clock

def receive (b : B) (floor : ℝ) : List Rec :=
  (b.read r).map (fun d => NativeLargeExteriorReceipts.receive p pos out stored d.val d.property floor)

theorem received (b : B) (floor : ℝ) : (receive p pos out stored b floor).length=(b.read r).length := List.length_map ..

def callback (engine : NativeLargeResident.Driver R Rec (Deposit es s) (clock.width:ℝ))
    (f : Frame (clock.width:ℝ)) (last : R) (bank : B) : R × B × List (Deposit es s) :=
  let input := receive p pos out stored bank f.slice.lower
  let run := engine.call f last input
  (run.1,post p pos out run.2 (bank.write r []),run.2)

def mount := callback p pos out stored C positive clock installed

theorem transfer (f : Frame (clock.width:ℝ)) (last : R) (bank : B) :
    let out := mount p pos out stored C positive clock f last bank
    let read := receive p pos out stored bank f.slice.lower
    count p pos out out.2.1+read.length=count p pos out bank+out.2.2.length ∧
      out.1.issued=last.issued+out.2.2.length := by
  let ds := receive p pos out stored bank f.slice.lower
  let run := (installed).call f last ds
  have before := cleared p pos out r bank
  have writes := posted p pos out run.2 (bank.write r [])
  refine ⟨?_,(NativeLargeResident.resumed p pos out stored C positive clock f last ds).2⟩
  change count p pos out (post p pos out run.2 (bank.write r []))+ds.length=count p pos out bank+run.2.length
  rw [writes,show ds.length=(bank.read r).length from received p pos out stored bank _]
  omega

end UndirectedSSSP.NativeLargeMailbox

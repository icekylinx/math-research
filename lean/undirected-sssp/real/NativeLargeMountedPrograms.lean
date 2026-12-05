import NativeLargeBaseResident
import NativeLargeZeroGate

/-! Allocate programs by the actual large-shell directory. Each recursive root owns its stored graph, permanent gate clock, and persistent local state. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeMountedPrograms
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeLargePivots (Stage)
open NativeLargeSubatoms (Node state)
open NativeLargeSubatomGraph (graph block)
open NativeLargeGateGeometry (Price)
open NativeLargeServiceCaps (gate ceiling)
open NativeLargeServiceLedger (Clock)
open NativeLargeExteriorReceipts (Deposit)
open NativeClockMachine (Frame)
set_option quotPrecheck false
set_option maxHeartbeats 650000

def gateClock (g : Price) (top : ℝ≥0) (positive : 0<top) : Clock g top :=
  match g with
  | none => ⟨top,positive,.inr (.inl ⟨rfl,rfl⟩)⟩
  | some a =>
    if empty : a=0 then ⟨top,positive,.inr (.inr (congrArg ((↑) : ℝ≥0→Price) empty))⟩
    else
      let pos : 0<a := lt_of_le_of_ne zero_le (Ne.symm empty)
      ⟨a,pos,.inl ⟨a,rfl,le_rfl,by simpa only [two_mul] using lt_add_of_pos_right a pos⟩⟩

variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)
variable (out : NativeSmallBranchInput.Result (NativeAuxiliaryForest.input p pos))
variable (C : Nat) (positive : 0<C)
local notation "B" => NativeLargeMailbox.Bank p pos out
local notation "D" => Deposit es s

structure Operator (B D : Type) where
  width : ℝ
  positive : 0<width
  span : ℝ≥0
  Memory : Type
  initial : ℝ→ℝ→Memory
  step : Frame width→Memory→B→Memory × B × List D
  sent : Memory→Nat
  limit : Nat
  unissued : ∀lo top,sent (initial lo top)=0
  closed : ∀f m b,sent (step f m b).1=sent m+(step f m b).2.2.length
  bounded : ∀m,sent m≤limit

def pack {r : Fin (4*n)} {t : Node n m} (found : (state p pos out).trees.get r=some t)
    (clock : Clock (gate p pos out found) (ceiling (graph p pos out found))) : Operator B D :=
  let compiled := NativeLargeResident.install p pos out found C positive clock
  let op := NativeLargeMailbox.callback p pos out found C positive clock compiled
  let edges := graph p pos out found
  let conn_ := NativeLargeSubatomGraph.connected p pos out found
  let start := (⟨0,(block p pos out found).positive⟩ : Fin (block p pos out found).size)
  let span := 2*NativeOrdinaryService.spare edges conn_ start j C positive clock.width clock.positive
    (NativeLargeServiceLedger.span p pos out found clock) 0
  ⟨clock.width,by exact_mod_cast clock.positive,span,NativeLargeResident.Resident p pos out found C positive clock,compiled.openAt,op,
    (fun x => x.issued),(NativeLargeExteriorRows.entries p pos out found).length,
    (fun _ _ => rfl),
    (fun f m b => (NativeLargeMailbox.transfer p pos out found C positive clock f m b).2),
    (fun m => (NativeLargeResident.lifetime p pos out found C positive clock m).1)⟩

def packBase {r : Fin (4*n)} {t : Node n m} (found : (state p pos out).trees.get r=some t)
    (clock : Clock (gate p pos out found) (ceiling (graph p pos out found))) : Operator B D :=
  let edges := graph p pos out found
  let con := NativeLargeSubatomGraph.connected p pos out found
  let first := (⟨0,(block p pos out found).positive⟩ : Fin (block p pos out found).size)
  let radius := NativeLargeBaseService.spare edges con first clock.width 0
  let engine := NativeLargeBaseResident.install p pos out found clock
  let step := NativeLargeBaseResident.callback p pos out found clock engine
  ⟨clock.width,by exact_mod_cast clock.positive,2*radius,NativeLargeBaseResident.Resident p pos out found clock,
    engine.openAt,step,(fun m => m.issued),(NativeLargeExteriorRows.crossings p pos out r).length,
    (fun _ _ => rfl),(fun f m b => NativeLargeBaseResident.counted p pos out found clock f m b),
    (fun m => NativeLargeBaseResident.lifetime p pos out found clock m)⟩

def root (k : Fin (4*n)) : Option (Operator B D) :=
  match found : (state p pos out).trees.get k with
  | none => none
  | some _ =>
    let edges := graph p pos out found
    let clock := gateClock (gate p pos out found) (ceiling edges) (NativeLargeServiceCaps.ceiling_pos edges)
    if NativeLocalModes.mode (block p pos out found).size j=.recursive then
      some (pack p pos out C positive found clock)
    else some (packBase p pos out found clock)

def table := Vector.ofFn (root p pos out C positive)

theorem read (k : Fin (4*n)) : (table p pos out C positive).get k=root p pos out C positive k := Vector.getElem_ofFn k.isLt

theorem limit (k : Fin (4*n)) : ((table p pos out C positive).get k).elim 0 Operator.limit≤NativeLargeExteriorRows.number p pos out k := by
  rw [read]
  unfold root NativeLargeExteriorRows.number
  split
  · exact le_rfl
  next t found =>
    split
    · exact le_rfl
    · change (NativeLargeExteriorRows.crossings p pos out k).length≤(NativeLargeExteriorRows.entries p pos out found).length
      rw [NativeLargeExteriorRows.count]
      omega

theorem mass : (∑k : Fin (4*n),((table p pos out C positive).get k).elim 0 Operator.limit)≤32*m+16*n :=
  (Finset.sum_le_sum (fun k _ => limit p pos out C positive k)).trans (NativeLargeExteriorRows.total p pos out)

end UndirectedSSSP.NativeLargeMountedPrograms

import NativeBranchAtomTrees
import NativeInducedParts
import NativeSubatomProgramCost

/-! Each positive calendar atom uses its own compact numbered graph.
A shared scatter preserves original vertex and parallel row identities.
The measured ordinary builder is run once per atom at distortion one. -/
noncomputable section
namespace UndirectedSSSP.NativeBranchAtomPrograms
open scoped NNReal BigOperators
open OriginalSSSP (Edges)
open LocalArms (Uses)
open Bottleneck (Path)
open NativeSmallBranchInput (Input)
variable {n m h : Nat} (P : Input n m h)
set_option quotPrecheck false
local notation "Q" => n
local notation "M" => m
local notation "bare" => P.edges
local notation "E" => P.edges
local notation "flags" => NativeBranchDispatch.flags P
local notation "groups" => NativeBareComponents.groups P.edges flags
local notation "parts" => NativeBareComponents.partition P.edges flags
local notation "owner" => NativeBranchDispatch.atom P
local notation "Atom" => NativeBranchDispatch.Atom P

abbrev vertices := NativeInducedParts.vertices P.edges flags
abbrev edges := NativeInducedParts.edges P.edges flags
abbrev graphs := NativeInducedParts.graphs P.edges flags
abbrev site := NativeInducedParts.site P.edges flags
abbrev index := NativeInducedParts.index P.edges flags
local notation "V" => vertices P
local notation "I" => edges P
local notation "graph" => graphs P

theorem connected (a : Atom) : TruncatedPrim.Connected (OriginalLocal.tagged (graph a)) :=
  NativeInducedParts.connected P.edges flags a

def start (a : Atom) : Fin (V a) := ⟨0,NativeInducedParts.positiveV P.edges flags a⟩

def stage := let localRows := graphs P
  fun a : Atom => NativeSubatomProgram.compile (localRows a) (connected P a) (start P a) 0

theorem volume (a : Atom) : V a<max 2 h := NativeBranchAtomTrees.volume P a

def catalog := let build := stage P
  (List.finRange (parts).1).map (fun a => (⟨a,build a⟩ : (a : Atom) × NativeSubatomProgram.Stage (V a) (I a)))

theorem staged (a : Atom) : (⟨a,stage P a⟩ : (b : Atom) × NativeSubatomProgram.Stage (V b) (I b))∈catalog P :=
  List.mem_map_of_mem (List.mem_finRange a)

theorem work : (∑a : Atom,NativeSubatomProgramCost.ops (graph a) (connected P a) (start P a) 0)≤
    6000*NativeSmallBranchInput.allowance n m h := by
  let k := Accounting.bits (Accounting.bits (h+4))
  have vertex : (∑a : Atom,V a)≤n :=
    (NativeGroupedSlots.bucket_mass (fun x => some (owner x)) (List.finRange n)).trans_eq List.length_finRange
  have bound (a : Atom) : NativeSubatomProgramCost.ops (graph a) (connected P a) (start P a) 0≤
      6000*(I a+V a*(1+k)) := by
    apply (NativeSubatomProgramCost.per_graph ..).trans
    apply Nat.mul_le_mul_left
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    have span := volume P a
    have size : V a+3≤h+4 := by omega
    have low := LocalCosts.bits_mono (LocalCosts.bits_mono size)
    change Accounting.bits (Accounting.bits (V a+3))+0+1≤1+k
    omega
  apply (Finset.sum_le_sum (fun a _ => bound a)).trans
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (NativeInducedParts.mass P.edges flags) (Nat.mul_le_mul_right _ (vertex.trans (Nat.le_succ n))))

end UndirectedSSSP.NativeBranchAtomPrograms

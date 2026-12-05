import NativeLargeParentBill
import NativeLargeOuterReserve

/-! The installed parent controller has total initial cursor credit at
most sixty times the number of original planning vertices. Empty roots
contribute zero and nonempty roots use their own real defining tree. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeDirectoryCredit
open scoped NNReal BigOperators
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeLargePivots (Stage)
open NativeLargeSubatoms (Node state directory)
open NativeLargeSubatomGraph (block graph)
open NativeLargeServiceLedger (Clock)
open NativeLargeServiceCaps (gate ceiling)
open NativeLargeParentAmortized (credit)
open NativeLargeMountedPrograms (gateClock pack packBase)
set_option quotPrecheck false
set_option maxHeartbeats 900000
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)
variable (out : NativeSmallBranchInput.Result (NativeAuxiliaryForest.input p pos)) (C : Nat) (positive : 0<C)
local notation "R" => Fin (4*n)
local notation "V" => fun r : R => ((directory p pos out).data.get r).size
local notation "table" => NativeLargeMountedPrograms.table p pos out C positive
local notation "compiled" => NativeLargeParentDispatch.install p pos out C positive

private theorem cap {r : R} {t : Node n m} (found : (state p pos out).trees.get r=some t)
    (clock : Clock (gate p pos out found) (ceiling (graph p pos out found))) :
    3*(2*((NativeLargeOuterReserve.length es t:ℝ)+(clock.width:ℝ))/(clock.width:ℝ)+3)≤15*(V r:ℝ) := by
  have bound := NativeLargeOuterReserve.volume p pos out found clock
  have vol : (NativeLargeOuterReserve.length es t:ℝ)≤2*(clock.width:ℝ)*(t.links.length:ℝ) := by exact_mod_cast bound
  have qp : 0<(clock.width:ℝ) := by exact_mod_cast clock.positive
  have width : 2*((NativeLargeOuterReserve.length es t:ℝ)+(clock.width:ℝ))/(clock.width:ℝ)≤4*(t.links.length:ℝ)+2 := by
    apply (div_le_iff₀ qp).mpr
    nlinarith only [vol]
  have named := congrArg List.length (NativeAtomBlock.exact (directory p pos out) (NativeLargeSubatoms.valid p pos out) r t found)
  have enough : t.links.length+1=V r := by
    rw [NativeLargeCertificateMass.size]
    simpa only [Vector.length_toList] using named.symm
  have exact_ : (t.links.length:ℝ)+1=(V r:ℝ) := by exact_mod_cast enough
  linarith [Nat.cast_nonneg (α:=ℝ) t.links.length]

theorem slot (r : R) : credit ((table).get r) none≤15*(V r:ℝ) := by
  rw [NativeLargeMountedPrograms.read]
  unfold NativeLargeMountedPrograms.root
  split
  · exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  next t found =>
    let clk := gateClock (gate p pos out found) (ceiling (graph p pos out found)) (NativeLargeServiceCaps.ceiling_pos _)
    have bound := cap p pos out found clk
    split
    · simpa only [credit,pack,NNReal.coe_mul,NNReal.coe_add,NNReal.coe_ofNat] using bound
    · simpa only [credit,packBase,NNReal.coe_mul,NNReal.coe_add,NNReal.coe_ofNat] using bound

theorem total : (∑r : R,credit ((table).get r) none)≤60*(n:ℝ) := by
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun r _ => slot p pos out C positive r)
  have size := NativeLargeSubatoms.leaves p pos out
  have volume : (∑r : R,(V r:ℝ))=4*(n:ℝ) := by exact_mod_cast size
  rw [←Finset.mul_sum,volume] at sum
  linarith only [sum]

theorem measured (events : List (NativeLargeParentBill.Event n)) :
    let run := NativeLargeParentBill.run p pos out compiled events (NativeLargeParentDispatch.start p pos out compiled)
    (NativeLargeParentBill.work run.work:ℝ)≤60*(n:ℝ)+3*events.length :=
  (NativeLargeParentBill.initial p pos out compiled events).trans (add_le_add_right (total p pos out C positive) _)

end UndirectedSSSP.NativeLargeDirectoryCredit

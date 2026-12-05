import NativeLargeParentDispatch
import NativeLargeParentAmortized

/-! Telescope the reported frame count and clock work of the actual
addressed dispatch over all installed subatoms and interleaved parent events. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeParentBill
open scoped NNReal BigOperators
open NativeLargeParentDispatch (Directory State Counts frame visit)
open NativeLargePivots (Stage)
open NativeClockMachine (Memo Parent)
open NativeLargeParentAmortized (credit spent)
open NativeOrdinaryWorldBanks (Pages)
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)
variable (out : NativeSmallBranchInput.Result (NativeAuxiliaryForest.input p pos))
variable (c : Directory p pos out)
set_option quotPrecheck false
set_option maxHeartbeats 950000
local notation "R" => Fin (4*n)
local notation "catalog" => c.entries.get
local notation "S" => State p pos out c
local notation "boss" => NativeLargeInternalRows.owner p pos out

def work (w : Counts) := w.tests+w.setup+w.probes+w.frames
def stock (clocks : Pages (fun _ : R => Option Memo)) := ∑k : R,credit (catalog k) (clocks.read k)

private theorem changed (clocks : Pages (fun _ : R => Option Memo)) (k : R) (next : Option Memo) :
    stock p pos out c (clocks.write k next)=stock p pos out c clocks+
      (credit (catalog k) next-credit (catalog k) (clocks.read k)) := by
  let d := credit (catalog k) next-credit (catalog k) (clocks.read k)
  have each (a : R) : credit (catalog a) ((clocks.write k next).read a)=
      credit (catalog a) (clocks.read a)+(if a=k then d else 0) := by
    by_cases eq : k=a
    · subst a
      rw [NativeOrdinaryWorldBanks.written,ite_eq_left rfl]
      dsimp only [d]
      ring
    · rw [NativeOrdinaryWorldBanks.other _ _ _ _ eq,ite_eq_right (Ne.symm eq),add_zero]
  unfold stock
  rw [Finset.sum_congr rfl (fun a _ => each a),Finset.sum_add_distrib]
  simp [d]

private theorem emitted (r : R) (list : List (NativeLargeResidentDirectory.Request (catalog r))) (st : S) :
    let next := list.foldl (frame p pos out c r) st
    next.cursors=st.cursors ∧ work next.work=work st.work+list.length := by
  induction list generalizing st with
  | nil => exact ⟨rfl,(Nat.add_zero _).symm⟩
  | cons h xs ih =>
    obtain ⟨clocks,count⟩ := ih (frame p pos out c r st h)
    refine ⟨clocks,?_⟩
    change work (xs.foldl (frame p pos out c r) (frame p pos out c r st h)).work=_
    rw [count]
    change st.work.tests+st.work.setup+st.work.probes+(st.work.frames+1)+xs.length=_
    simp only [List.length_cons,work]
    omega

theorem step {tag : Option ℝ} (parent : Parent tag) (copy : LocalCopies.Copy n) (st : S) :
    let next := visit p pos out c parent copy st
    (work next.work:ℝ)+stock p pos out c next.cursors≤(work st.work:ℝ)+stock p pos out c st.cursors+3 := by
  let root := boss (NativeWideBlocks.index copy)
  let cheapest := fun _ : Unit => (st.minima.read root).map (fun v => (v:ℝ))
  let call := NativeLargeParentClock.plan parent (st.cursors.read root) cheapest (catalog root)
  let entered : S := {st with cursors := st.cursors.write root call.cursor,
    work := {st.work with tests := st.work.tests+call.tests,setup := st.work.setup+call.setup,
      probes := st.work.probes+call.probes}}
  obtain ⟨clocks,count⟩ := emitted p pos out c root call.frames entered
  change (work (call.frames.foldl (frame p pos out c root) entered).work:ℝ)+
    stock p pos out c (call.frames.foldl (frame p pos out c root) entered).cursors≤_
  rw [clocks,count]
  change ((st.work.tests+call.tests+(st.work.setup+call.setup)+(st.work.probes+call.probes)+st.work.frames+
    call.frames.length:Nat):ℝ)+stock p pos out c (st.cursors.write root call.cursor)≤_
  rw [changed]
  have fee := NativeLargeParentAmortized.paid (catalog root) parent (st.cursors.read root) cheapest
  change (spent call:ℝ)+credit (catalog root) call.cursor≤credit (catalog root) (st.cursors.read root)+3 at fee
  simp only [work,spent,Nat.cast_add] at fee ⊢
  linarith only [fee]

abbrev Event (n : Nat) := (w : Option ℝ) × Parent w × LocalCopies.Copy n

def run (xs : List (Event n)) (st : S) := xs.foldl
  (fun v e => visit p pos out c e.2.1 e.2.2 v) st

theorem trace (xs : List (Event n)) (st : S) :
    let next := run p pos out c xs st
    (work next.work:ℝ)+stock p pos out c next.cursors≤(work st.work:ℝ)+stock p pos out c st.cursors+3*xs.length := by
  induction xs generalizing st with
  | nil => simp [run]
  | cons e xs ih =>
    let next := visit p pos out c e.2.1 e.2.2 st
    have now := step p pos out c e.2.1 e.2.2 st
    have later := ih next
    change (work (run p pos out c xs next).work:ℝ)+stock p pos out c (run p pos out c xs next).cursors≤_
    change (work next.work:ℝ)+stock p pos out c next.cursors≤_ at now
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [now,later]

theorem initial (xs : List (Event n)) :
    (work (run p pos out c xs (NativeLargeParentDispatch.start p pos out c)).work:ℝ)≤
      (∑k : R,credit (catalog k) none)+3*xs.length := by
  let start := NativeLargeParentDispatch.start p pos out c
  let next := run p pos out c xs start
  have paid := trace p pos out c xs start
  have prior : stock p pos out c start.cursors=∑k : R,credit (catalog k) none :=
    Finset.sum_congr rfl (fun k _ => congrArg (credit (catalog k)) (NativeOrdinaryWorldBanks.prepared _ k))
  have nn : 0≤stock p pos out c next.cursors := Finset.sum_nonneg (fun _ _ => NativeLargeParentAmortized.nonnegative _ _)
  change (work next.work:ℝ)+stock p pos out c next.cursors≤(0:ℝ)+stock p pos out c start.cursors+3*xs.length at paid
  rw [prior,zero_add] at paid
  exact (le_add_of_nonneg_right nn).trans paid

end UndirectedSSSP.NativeLargeParentBill

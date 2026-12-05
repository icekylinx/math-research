import NativeWarmCharges
import NativeDonorCharges

/-! Execute each master update at its current population and charge the whole
sequence at a common bound. The bound only occurs in the proof potential. -/

noncomputable section
namespace UndirectedSSSP.NativeSoftBodyOwnerMasterBound
open NativeWarmCharges
open NativeWarmResidency (Entry Status)
open HandledHeap (liveSet)

theorem choice (slot : Option Entry) (op : Command) (sound : ∀ e, slot=some e → e.Sound) :
    reserve (choose slot op).1 ≤ reserve slot + 3*(choose slot op).2 := by
  cases slot with
  | none =>
    cases op <;> simp [choose,reserve,Status.credit]
  | some e =>
    cases op with
    | install other => simp [choose]
    | detach => simp [choose,reserve]
    | offer v =>
      simpa [choose,reserve] using NativeWarmResidency.reduce_credit e v
    | reject base cut =>
      by_cases eligible : e.status.uncorrected=true
      · have paid := NativeWarmResidency.reject_credit e (sound e rfl) base cut eligible
        simp only [choose,eligible,ite_true,reserve,Nat.mul_zero,Nat.add_zero]
        omega
      · simp [choose,eligible]

theorem uniform {s : Store n} (good : Good s) (a : Action n) (now bound : Nat)
    (live : (liveSet s.master.forest).card≤now) (room : now≤bound)
    (legal : Admissible (s.slots.get a.group) a.op) :
    let out := step now s a
    Good out.state ∧ out.work + energy bound out.state ≤
      energy bound s + 31 + unit bound*(3*out.installs) := by
  let out := step now s a
  obtain ⟨ok,paid⟩ := step_paid good a now live legal
  have before := balance_change s a now
  have chosen := choice (s.slots.get a.group) a.op (good.sound a.group)
  have credits : balance out.state ≤ balance s + 3*out.installs := by
    change balance out.state + reserve (s.slots.get a.group) =
      balance s + reserve (choose (s.slots.get a.group) a.op).1 at before
    change balance out.state ≤ balance s + 3*(choose (s.slots.get a.group) a.op).2
    omega
  have logs : now.log2≤bound.log2 := by
    rcases Nat.eq_zero_or_pos now with rfl | pos
    · simp
    · exact (Nat.le_log2 (pos.trans_le room).ne').mpr ((Nat.log2_self_le pos.ne').trans room)
  have monotone : unit now ≤ unit bound := Nat.mul_le_mul_left 257 (Nat.add_le_add_right logs 1)
  let extra := unit bound-unit now
  have splitUnit : unit bound=unit now+extra := by dsimp [extra];omega
  have reservePaid := Nat.mul_le_mul_left extra credits
  rw [Nat.mul_add] at reservePaid
  refine ⟨ok,?_⟩
  change out.work + (HeapDeleteCost.workPotential out.state.master.forest + unit now * balance out.state) ≤
    HeapDeleteCost.workPotential s.master.forest + unit now * balance s + 31 + unit now*(3*out.installs) at paid
  change out.work + (HeapDeleteCost.workPotential out.state.master.forest + unit bound * balance out.state) ≤
    HeapDeleteCost.workPotential s.master.forest + unit bound * balance s + 31 + unit bound*(3*out.installs)
  rw [splitUnit]
  simp only [Nat.add_mul]
  omega

theorem restoration (bound releases : Nat) (positive : 0<releases) :
    unit bound ≤ 257*(releases*(bound.log2-releases.log2+4)) :=
  Nat.mul_le_mul_left 257 (NativeDonorCharges.one_restore bound releases positive)

end UndirectedSSSP.NativeSoftBodyOwnerMasterBound

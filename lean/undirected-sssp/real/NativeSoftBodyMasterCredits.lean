import NativeSoftBodyFusedRoster

/-! Count live master credits through the actual resident decrease,
attempted attachment and first-header installation. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyMasterCredits
open NativeSoftBodyFusedDonor (State)
open NativeSoftBodyFusedRoster (Directory)
open NativeSoftBodyFusedIntake (GroupRow)
open NativeWarmCharges (Store balance reserve step)

theorem offer (s : Store m) (i : Fin m) (z : ℝ) :
    balance (step m s ⟨i,.offer z⟩).state≤balance s := by
  have eq := NativeWarmCharges.balance_change s ⟨i,.offer z⟩ m
  cases old : s.slots.get i with
  | none => simpa only [old,NativeWarmCharges.choose,reserve,Nat.add_zero] using eq.le
  | some e =>
    simp only [old,NativeWarmCharges.choose,reserve] at eq
    have loss := NativeWarmResidency.reduce_credit e z
    omega

theorem lower (s : State n m) (x : Fin n) (z : ℝ) :
    balance (NativeSoftBodyFusedIntake.offer s x z).1.master≤balance s.master := by
  cases actual : s.world.donors.position.get x with
  | none => simp [NativeSoftBodyFusedIntake.offer,NativeSoftBodyPriorityUpdates.offer,actual]
  | some i =>
    simp only [NativeSoftBodyFusedIntake.offer,NativeSoftBodyPriorityUpdates.offer,actual,NativeSoftBodyPriorityUpdates.resident]
    exact offer s.master i z

theorem attach (s : State n m) (i : Fin m) (x : Fin n) (z : ℝ) :
    balance (NativeSoftBodyFusedIntake.attach s i x z).state.master≤balance s.master := by
  unfold NativeSoftBodyFusedIntake.attach
  split
  · exact offer s.master i z
  · exact le_rfl

theorem submitted (d : Directory n m) (s : State n m) (x : Fin n) (z : ℝ) :
    balance (NativeSoftBodyFusedRoster.submit d s x z).state.master≤balance s.master := by
  let one := NativeSoftBodyFusedIntake.offer s x z
  have kept := lower s x z
  change balance one.1.master≤balance s.master at kept
  unfold NativeSoftBodyFusedRoster.submit
  cases rest : one.2.1 with
  | none => simpa only [show (NativeSoftBodyFusedIntake.offer s x z).2.1=none from rest] using kept
  | some pair =>
    obtain ⟨y,k⟩ := pair
    simp only [show (NativeSoftBodyFusedIntake.offer s x z).2.1=some (y,k) from rest]
    cases chosen : d.membership.get y with
    | none => exact kept
    | some i => exact (attach one.1 i y k).trans kept

theorem issued (s : Store m) (i : Fin m) (e : NativeWarmResidency.Entry) :
    let out := step m s ⟨i,.install e⟩
    balance out.state≤balance s+3*out.installs := by
  have eq := NativeWarmCharges.balance_change s ⟨i,.install e⟩ m
  change balance (step m s ⟨i,.install e⟩).state≤balance s+3*(NativeWarmCharges.choose (s.slots.get i) (.install e)).2
  cases old : s.slots.get i with
  | none =>
    simp only [NativeWarmCharges.choose,reserve,old,Nat.add_zero] at eq
    change balance (step m s ⟨i,.install e⟩).state=balance s+3 at eq
    simpa only [NativeWarmCharges.choose,Nat.mul_one] using eq.le
  | some prev =>
    simp only [old,NativeWarmCharges.choose] at eq
    simp only [NativeWarmCharges.choose,Nat.mul_zero,Nat.add_zero]
    omega

theorem installed (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room) (rows : Vector GroupRow m)
    (s : State n m) (j : Fin m) :
    let out := NativeSoftBodyFusedIntake.install owners headers rows s j
    balance out.state.master≤balance s.master+3*out.installs := by
  unfold NativeSoftBodyFusedIntake.install
  dsimp only
  split
  · split
    · exact issued _ _ _
    · exact le_rfl
  · exact le_rfl

end UndirectedSSSP.NativeSoftBodyMasterCredits

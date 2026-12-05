import NativeSoftBodyFusedRoster

/-! An occupied master slot retains its group's compiled side and
unit through offers, corrections, detachments and reinstalls. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyFusedLayout
open NativeSoftBodyFusedDonor (State)
open NativeSoftBodyFusedIntake (GroupRow)
open NativeWarmCharges (Store Action Command)
open NativeWarmResidency (Entry)
open NativeSoftBodyFusedRoster (Directory)

def Matches (r : GroupRow) (e : Entry) := e.left=r.left ∧ e.width=r.width

def Layout (rows : Vector GroupRow m) (master : Store m) :=
  ∀i e,master.slots.get i=some e → Matches (rows.get i) e

theorem empty (rows : Vector GroupRow m) : Layout rows (NativeWarmCharges.empty m) := by
  intro i e seen; simp [NativeWarmCharges.empty,Vector.get] at seen

theorem change (rows : Vector GroupRow m) (master : Store m) (ok : Layout rows master) (act : Action m)
    (correct : ∀e,act.op=.install e → Matches (rows.get act.group) e) :
    Layout rows (NativeWarmCharges.step m master act).state := by
  intro i e seen
  change (NativeDonorBank.set master.slots act.group (NativeWarmCharges.choose (master.slots.get act.group) act.op).1).get i=some e at seen
  rw [NativeDonorBank.read_set] at seen
  by_cases eq : i=act.group
  · subst i;rw [ite_eq_left rfl] at seen
    cases old : master.slots.get act.group with
    | none =>
      cases op : act.op with
      | install inserted => simp [old,op,NativeWarmCharges.choose] at seen;cases seen;exact correct inserted op
      | offer | detach | reject => simp [old,op,NativeWarmCharges.choose] at seen
    | some prev =>
      have before := ok _ prev old
      cases op : act.op with
      | install => simp [old,op,NativeWarmCharges.choose] at seen;exact seen ▸ before
      | detach => simp [old,op,NativeWarmCharges.choose] at seen
      | reject base cut =>
        cases un : prev.status.uncorrected <;> simp [old,op,NativeWarmCharges.choose,un] at seen <;> cases seen <;> exact before
      | offer value =>
        by_cases smaller : value<prev.minimum <;> simp [old,op,NativeWarmCharges.choose,NativeWarmResidency.Entry.reduce,smaller] at seen <;>
          cases seen <;> exact before
  · exact ok _ e (by simpa only [ite_eq_right eq] using seen)

theorem install (owners : Array Nat) (headers : NativeSoftBodyWarmProgram.Page room) (rows : Vector GroupRow m)
    (s : State n m) (ok : Layout rows s.master) (i : Fin m) :
    Layout rows (NativeSoftBodyFusedIntake.install owners headers rows s i).state.master := by
  unfold NativeSoftBodyFusedIntake.install
  dsimp only
  split
  · split
    · apply change rows s.master ok
      intro e eq;cases eq;exact ⟨rfl,rfl⟩
    · exact ok
  · exact ok

theorem offered (rows : Vector GroupRow m) (s : State n m) (ok : Layout rows s.master) (x : Fin n) (v : ℝ) :
    Layout rows (NativeSoftBodyFusedIntake.offer s x v).1.master := by
  cases hit : s.world.donors.position.get x with
  | none => simpa [NativeSoftBodyFusedIntake.offer,NativeSoftBodyPriorityUpdates.offer,hit] using ok
  | some i =>
    simp only [NativeSoftBodyFusedIntake.offer,NativeSoftBodyPriorityUpdates.offer,hit]
    exact change rows s.master ok _ (by simp)

theorem attached (rows : Vector GroupRow m) (s : State n m) (ok : Layout rows s.master) (i : Fin m) (x : Fin n) (v : ℝ) :
    Layout rows (NativeSoftBodyFusedIntake.attach s i x v).state.master := by
  unfold NativeSoftBodyFusedIntake.attach
  split
  · exact change rows s.master ok _ (by simp)
  · exact ok

theorem submitted (d : Directory n m) (s : State n m) (ok : Layout d.rows s.master) (x : Fin n) (v : ℝ) :
    Layout d.rows (NativeSoftBodyFusedRoster.submit d s x v).state.master := by
  have at_ := offered d.rows s ok x v
  unfold NativeSoftBodyFusedRoster.submit
  dsimp only
  split
  · exact at_
  · split
    · exact at_
    · exact attached _ _ at_ _ _ _

theorem observed (compare : DecidableLE ℝ) (src : NativeSoftBodyEulerQueries.Index) (dir : Array Nat)
    (data : Array NativeCutTable.Face) (whereAt : Nat) (key : ℝ) (hook : NativeSoftBodyFusedMaster.Hook)
    (page : NativeSoftBodyFusedDonor.Page n m) (groups : Vector NativeSoftBodyFusedRegions.Descriptor m)
    (rows : Vector GroupRow m) (s : State n m) (ok : Layout rows s.master) :
    Layout rows (NativeSoftBodyFusedDonor.step compare src dir data whereAt key hook page groups s).state.master := by
  unfold NativeSoftBodyFusedDonor.step
  cases dec : NativeSoftBodyFusedMaster.inspect src dir data whereAt key hook s.master groups with
  | stop => exact ok
  | update act =>
    obtain ⟨base,cut,kind⟩ := NativeSoftBodyFusedMaster.update_shape _ _ _ _ _ _ _ _ act dec
    exact change rows s.master ok act (by simp [kind])
  | release i cut => exact change rows s.master ok _ (by simp)

end UndirectedSSSP.NativeSoftBodyFusedLayout

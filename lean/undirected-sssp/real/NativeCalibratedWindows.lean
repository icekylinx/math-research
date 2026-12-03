import CompleteNativeGrid
import NativeDemandPrices

/-! Feasible original paths provide administrative upper keys for a
supplied layout. The uniform grid gives a reference execution of that
layout at its real archived entry keys. -/

noncomputable section

namespace UndirectedSSSP.NativeCalibratedWindows

open scoped NNReal
open NativeRoles (Address Placement)
open NativeRootForest (Job)
open NativeSelectedPaths (graph hard)
open NativeDemandPrices (TimedHardRead)
open OriginalOutput (OriginalWalk IsDistance)
open CompleteNativeGrid (PositiveWidths)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
variable {p : OriginalMarks.Prepared es s k} (g : HardeningPipeline.Geometry es p)

def roleForce (upper : Vector ℝ≥0 n) (a : Address n) : ℝ :=
  let row := (NativeRoles.table g).get a.site
  match a.role.kind with
  | .hard => upper.get a.site
  | .firstGroup => (upper.get row.host : ℝ)-row.envelope.b.eval
  | .early => (upper.get row.host : ℝ)-16*row.envelope.beta
  | .late => (upper.get row.host : ℝ)+16*row.envelope.beta

theorem force_ge (upper : Vector ℝ≥0 n)
    (attained : ∀ v, OriginalWalk (graph es) s v (upper.get v))
    (dist : Fin n → ℝ≥0) (metric : ∀ v, IsDistance (graph es) s v (dist v)) (a : Address n) :
    (NativeRoles.baselines g dist metric).baseline a.index.val ≤ roleForce g upper a := by
  have feasible (v : Fin n) : (dist v : ℝ)≤(upper.get v:ℝ) := (metric v).2 _ (attained v)
  unfold RoleBaselines.Model.baseline NativeRoles.baselines roleForce
  simp only [NativeRoles.Address.decode_index]
  cases a.role.kind <;> first | exact feasible _ | exact sub_le_sub_right (feasible _) _ |
    exact add_le_add (feasible _) le_rfl

def withForce (upper : Vector ℝ≥0 n) (job : Job (Address n) (Address n)) : Job (Address n) (Address n) :=
  {job with force := fun _ a => roleForce g upper a}

def compile (upper : Vector ℝ≥0 n) (job : Job (Address n) (Address n)) (positive : PositiveWidths job.tree) :
    Job (Address n) (Address n) :=
  CompleteNativeGrid.uniformJob (withForce g upper job) positive

theorem compiled_calibrated (upper : Vector ℝ≥0 n)
    (attained : ∀ v, OriginalWalk (graph es) s v (upper.get v))
    (dist : Fin n → ℝ≥0) (metric : ∀ v, IsDistance (graph es) s v (dist v))
    (job : Job (Address n) (Address n)) (positive : PositiveWidths job.tree)
    (placed : Placement n) (bottom : Address n → ℝ)
    (ports : job.location.ports=NativeRoles.ports g placed job.id bottom) :
    (compile g upper job positive).Calibrated (NativeRoles.baselines g dist metric) (graph es) s Address.site := by
  intro book _ a
  change (NativeRoles.baselines g dist metric).baseline (job.location.ports.template a).address ≤ roleForce g upper a
  rw [ports]
  exact force_ge g upper attained dist metric a

theorem compiled_covers (upper : Vector ℝ≥0 n) (job : Job (Address n) (Address n))
    (positive : PositiveWidths job.tree) (rows : PhysicalBusiness.GraphRows (graph es) Address.site)
    (book : ClosedPhysicalRoot.Book (Address n) (Address n))
    (inverse : ∀ pos a, job.location.handle pos = some a → job.location.address a=pos)
    (install : ∀ a, job.handles.Owns a → NativeCalendarCoverage.Installed job.location a) :
    (compile g upper job positive).Covers rows book :=
  CompleteNativeGrid.uniform_job_covers (withForce g upper job) positive rows book inverse install

theorem compiled_source_force (upper : Vector ℝ≥0 n) (zero : upper.get s=0)
    (job : Job (Address n) (Address n)) (positive : PositiveWidths job.tree)
    (book : ClosedPhysicalRoot.Book (Address n) (Address n)) :
    (compile g upper job positive).force book (hard s)=0 := by
  change (upper.get s : ℝ)=0
  rw [zero,NNReal.coe_zero]

end UndirectedSSSP.NativeCalibratedWindows

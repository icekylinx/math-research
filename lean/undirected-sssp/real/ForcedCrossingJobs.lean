import ForcedCrossingRegression
import IndexedRootForest
import NativeCalendarCoverage

/-! A concrete forest of seven singleton native calendars for the
forced-crossing fixture. The roots run in vertex order, and only the
source is seeded. Every other root needs an incoming physical offer. -/

noncomputable section

namespace UndirectedSSSP.ForcedCrossingJobs

open scoped NNReal
open MarkTree (Site)
open NativeRoles (Address Role Placement)
open NativeRootForest (Job)
open NativeSelectedPaths (Context CoversSite IsHard)
open ForcedCrossingRegression (numbered distance)
open OriginalOutput (IsDistance)
open NativeCuts (Clock)

local instance : Clock ℝ := ProxyCalendar.realClock

abbrev Vertex := Fin 7
abbrev Ticket := Address 7

variable {W : ℝ≥0} {k : Nat} {p : OriginalMarks.Prepared (numbered W) (0 : Vertex) k}
variable (geometry : HardeningPipeline.Geometry (numbered W) p)

/-- Give every role, including the passive slots, its physical site's root. -/
def placement : Placement 7 :=
  ⟨fun a => a.site.val, fun a => a.site.val⟩

def ticket (v : Vertex) : Ticket :=
  ⟨v, if ((NativeRoles.table geometry).get v).hard then .hard else .late⟩

def force (a : Ticket) : ℝ :=
  let top : ℝ := W + 3
  let data := (NativeRoles.table geometry).get a.site
  match a.role with
  | .hard => if a.site = 0 then 0 else top
  | .sentinel => top - data.envelope.b.eval
  | .early => top - 16 * data.envelope.beta
  | .late => top + 16 * data.envelope.beta
  | _ => top

private theorem vertex_unique {b : Bool} (a : Site (MarkTree.Tree.vertex (D := ℝ) b)) :
    a = .vertex b := by cases a; rfl

def location (v : Vertex) :
    NativePhysicalCalendar.Addressing Ticket Ticket (.vertex ((NativeRoles.table geometry).get v).hard) :=
  ⟨NativeRoles.ports geometry placement v.val (fun _ => 0),
    fun _ => some (ticket geometry v),
    fun _ => .vertex ((NativeRoles.table geometry).get v).hard⟩

def job (v : Vertex) : Job Ticket Ticket :=
  ⟨.vertex ((NativeRoles.table geometry).get v).hard, location geometry v,
    .leaf (ticket geometry v),
    (fun _ _ found => Option.some.inj found.symm),
    (fun _ => force geometry),
    (fun _ => NativePhysicalCalendar.leaf _)⟩

def indexedJobs : List (IndexedRootForest.Job Ticket Ticket 7) :=
  (List.finRange 7).map fun v => ⟨job geometry v,v,rfl⟩

@[simp] theorem job_id (v : Vertex) : (job geometry v).id = v.val := rfl

def jobs : List (Job Ticket Ticket) :=
  (List.finRange 7).map (job geometry)

@[simp] theorem original_jobs : (indexedJobs geometry).map IndexedRootForest.Job.original = jobs geometry := by
  simp [indexedJobs,jobs,List.map_map]

theorem ordered : (jobs geometry).Pairwise (fun a b => a.id < b.id) := by
  apply List.pairwise_map.mpr
  have sorted : (List.finRange 7).Pairwise (fun a b => a.val < b.val) := by decide
  exact sorted

def context (factor : ℝ≥0) : Context geometry where
  factor := factor
  placed := placement
  ready := fun _ => none
  seeds := [0]
  jobs := jobs geometry
  ordered := ordered geometry
  ports := by
    intro j member
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp member
    exact ⟨fun _ => 0,rfl⟩

theorem covers (factor : ℝ≥0) (v : Vertex) :
    CoversSite (context geometry factor) (ticket geometry v) := by
  let current := job geometry v
  refine ⟨current,List.mem_map.mpr ⟨v,List.mem_finRange v,rfl⟩,rfl,rfl,?_⟩
  intro book _
  apply NativeCalendarCoverage.covers_of_sweep current (context geometry factor).rows book
  · intro site a _
    exact (vertex_unique site).symm
  · intro a owned
    change a = ticket geometry v at owned
    subst a
    rfl
  · apply NativeCalendarCoverage.Sweep.leaf

theorem hard_covers (factor : ℝ≥0) (v : Vertex) (isHard : IsHard geometry v) :
    CoversSite (context geometry factor) (NativeSelectedPaths.hard v) := by
  have eq : ticket geometry v = NativeSelectedPaths.hard v := by simp [ticket,isHard]
  rw [← eq]
  exact covers geometry factor v

theorem late_covers (factor : ℝ≥0) (v : Vertex) (soft : ((NativeRoles.table geometry).get v).hard = false) :
    CoversSite (context geometry factor) (⟨v,.late⟩ : Ticket) := by
  have eq : ticket geometry v = ⟨v,.late⟩ := by simp [ticket,soft]
  rw [← eq]
  exact covers geometry factor v

theorem indexed_registered (factor : ℝ≥0) :
    IndexedRootForest.RegisteredRows (IndexedRootForest.roleRoots (0 : Vertex) placement)
      (context geometry factor).rows :=
  IndexedRootForest.compile_registered geometry factor placement _

/-- The fixture can use the direct-address archive without changing its
physical book or any of its opened-root records. -/
theorem indexed_run (compare : DecidableLE ℝ) (factor : ℝ≥0) :
    (IndexedRootForest.run compare (IndexedRootForest.roleRoots (0 : Vertex) placement)
      (context geometry factor).rows (indexed_registered geometry factor) [0] (indexedJobs geometry)
      (GraphForest.initial (NativeSelectedPaths.hard (0 : Vertex))) (by
        simp [IndexedRootForest.RoutedArchive,GraphForest.initial])).output =
      (context geometry factor).run := by
  rw [IndexedRootForest.run_initial_exact,original_jobs]
  rfl

theorem metric (v : Vertex) : IsDistance (NativeSelectedPaths.graph (numbered W)) 0 v (distance W v) := by
  rw [ForcedCrossingRegression.numbered_graph]
  exact ForcedCrossingRegression.shortest W v

private theorem distance_bound (v : Vertex) : (distance W v : ℝ) ≤ (W : ℝ) + 3 := by
  fin_cases v <;> simp [ForcedCrossingRegression.distance,Vector.get,NNReal.coe_add]
  all_goals linarith [W.coe_nonneg]

private theorem baseline_at (a : Ticket) :
    (NativeRoles.baselines geometry (distance W) metric).baseline a.index =
      (match a.role.kind with
      | .hard => (distance W a.site : ℝ)
      | .firstGroup => (distance W ((NativeRoles.table geometry).get a.site).host : ℝ) -
          ((NativeRoles.table geometry).get a.site).envelope.b.eval
      | .early => (distance W ((NativeRoles.table geometry).get a.site).host : ℝ) -
          16 * ((NativeRoles.table geometry).get a.site).envelope.beta
      | .late => (distance W ((NativeRoles.table geometry).get a.site).host : ℝ) +
          16 * ((NativeRoles.table geometry).get a.site).envelope.beta) := by
  unfold RoleBaselines.Model.baseline
  simp only [NativeRoles.baselines, NativeRoles.Address.decode_index]
  cases a.role.kind <;> rfl

private theorem force_bound (a : Ticket) :
    (NativeRoles.baselines geometry (distance W) metric).baseline a.index ≤ force geometry a := by
  rw [baseline_at]
  rcases a with ⟨x,r⟩
  let data := (NativeRoles.table geometry).get x
  have host := distance_bound (W := W) data.host
  have here := distance_bound (W := W) x
  cases r with
  | hard =>
    change (distance W x : ℝ) ≤ if x = 0 then 0 else (W : ℝ) + 3
    by_cases atZero : x = 0
    · subst x
      simp [ForcedCrossingRegression.distance,Vector.get]
    · simpa only [ite_eq_right atZero] using here
  | entry => exact here
  | receipt => exact here
  | sentinel => exact sub_le_sub_right host data.envelope.b.eval
  | early => exact sub_le_sub_right host (16 * data.envelope.beta)
  | late => exact add_le_add_left host (16 * data.envelope.beta)
  | earlyClone => exact here
  | lateClone => exact here

/-- The administrative cap bounds each role's real baseline using public
fixture weights and compiled envelope offsets. The source force is zero. -/
theorem calibrated (v : Vertex) :
    (job geometry v).Calibrated (NativeRoles.baselines geometry (distance W) metric)
      (NativeSelectedPaths.graph (numbered W)) 0 Address.site := by
  intro _ _ a
  exact force_bound geometry a

end UndirectedSSSP.ForcedCrossingJobs

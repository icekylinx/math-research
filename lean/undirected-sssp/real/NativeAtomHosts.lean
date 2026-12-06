import NativeAtomFibers
import NativeCenterLegs
import NativeLegCoordinates

/-! The cold machine uses the actual hard host and role phase even
when its local clock entry is an active center. Connect those two
coordinate systems by the retained original host arm, with its actual
radius paid by a short occurrence. -/
noncomputable section
namespace UndirectedSSSP.NativeAtomHosts
open scoped NNReal
open NativeAtomSnapshot (Raw)
open NativeAtomPorts (Atom)
open NativeRoles (Address)
open NativeLocalCenters (number decode center stub)
open NativeClockGaps (Anchors Leg Route)
open NativeSelectedPaths (graph)
variable {n m k q : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {ports : Fin q→Address n} {K factor : ℝ≥0}
    {one : 1≤K} {ε cap : ℝ≥0} {a : Atom g ports K factor}
set_option maxHeartbeats 1800000

def hosts (g : HardeningPipeline.Geometry es p) (ports : Fin q→Address n) (phase : Fin q→ℝ) : Anchors (Fin q) (Fin n) :=
  ⟨fun i => ((NativeRoles.table g).get (ports i).site).host,phase⟩

def radius (c : Raw one ε cap a) (i : Fin q) : ℝ≥0 :=
  if c.active.get i then NativeShortestDependencies.radius g (ports i).site else 0

def enter (c : Raw one ε cap a) (phase : Fin q→ℝ) (i : Fin q) :
    Route (graph es) ((hosts g ports phase).site i)
      ((NativeCenterLegs.points g ports phase).site (number (c.point i))) (radius c i) := by
  cases on : c.active.get i with
  | false =>
    simpa only [hosts,NativeCenterLegs.points,Raw.point,on,Bool.false_eq_true,ite_eq_right not_false,
      radius,NativeLocalCenters.decode_number,stub,NativeLocalCenters.site] using
      (Route.point ((hosts g ports phase).site i) : Route (graph es) _ _ 0)
  | true =>
    have arm := (NativeRoles.host_sound g (ports i).site).2
    let route := Classical.choice (NativeCenterLegs.numbered arm)
    simpa [hosts,NativeCenterLegs.points,Raw.point,on,radius,
      NativeLocalCenters.decode_number,center,NativeLocalCenters.site,NativeRoles.table_read] using route

theorem phase (c : Raw one ε cap a) (clock : Fin q→ℝ) (i : Fin q) :
    (hosts g ports clock).offset i=(NativeCenterLegs.points g ports clock).offset (number (c.point i)) := by
  unfold Raw.point
  split <;> simp [hosts,NativeCenterLegs.points,NativeLocalCenters.decode_number,center,stub,NativeCenterLegs.offset]

theorem paid (c : Raw one ε cap a) (i : Fin q) : (ε/5)*radius c i≤cap := by
  cases on : c.active.get i with
  | false => simp [radius,on]
  | true =>
    have active : i∈NativeCenterWords.active (a.shortRows ε cap) := by
      apply (NativeCenterWords.active_exact _ i).mpr
      rw [c.active_exact,c.short_exact] at on
      exact (NativeCenterWords.activeMask_exact _ i).mp on
    simpa only [radius,on,ite_true,NativeLocalCenters.shoulder] using (NativeAtomCeilings.shoulder_paid one ε cap a i active).le

def transfer (c : Raw one ε cap a) (clock : Fin q→ℝ) (i j : Fin q)
    (leg : Leg (graph es) (NativeCenterLegs.points g ports clock) (number (c.point i)) (number (c.point j))) :
    Leg (graph es) (hosts g ports clock) i j :=
  NativeLegCoordinates.through leg i j (enter c clock i) (enter c clock j).back (phase c clock i) (phase c clock j)

theorem cost (c : Raw one ε cap a) (clock : Fin q→ℝ) (i j : Fin q)
    (leg : Leg (graph es) (NativeCenterLegs.points g ports clock) (number (c.point i)) (number (c.point j))) :
    (transfer c clock i j leg).cost=(radius c i:ℝ)+leg.cost+(radius c j:ℝ) :=
  NativeLegCoordinates.through_cost ..

end UndirectedSSSP.NativeAtomHosts

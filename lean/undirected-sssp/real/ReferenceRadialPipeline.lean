import ReferenceRadialNamed
import ReferenceRadialReplay

/-! Supply the owner-change proof for the actual original-ID radial
compiler using its indexed detours and recovered owner arms. -/

noncomputable section

namespace UndirectedSSSP.ReferenceRadialPipeline

open scoped NNReal
open NativeRadialEnvelope (Parameters)
open OriginalOutput (OriginalWalk IsDistance)
open ReferenceRadialNamed (physicalJ slot slot_site physicalJ_host)
open ReferenceDetourLedger (owner detours)
open RadialWidePeak (host Step OwnerChange)
open NativeSelectedPaths (graph)

variable {n m k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
  {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
  {included : ∀ v, OriginalMarks.selected p v=true → g.stage.hard.get v=true}

local notation "Result" => ReferencePivots.Result g included

theorem host_arm (out : Result) (η : ℝ≥0) (positive : ∀ i,0<(es i).cost) (v : Fin n) :
    ∃ cost, OriginalWalk (graph es) (host g v) (owner out (host g v)) cost ∧
      cost≤physicalJ out η positive (host g v) := by
  obtain ⟨cost,walk,bound⟩ := ReferenceRadialReplay.J_original out η positive (slot out v)
  have actual : HostReference.site out.reference.index (ReferenceRadialReplay.owner out (slot out v)) =
      owner out (HostReference.site out.reference.index (slot out v)) := by
    rw [ReferenceDetourLedger.owner_hard]
    unfold ReferenceRadialReplay.owner
    exact ReferenceDetours.pivot_host_site out _
  rw [actual,slot_site] at walk
  exact ⟨cost,ZeroContraction.reverse_walk walk,(physicalJ_host out η positive v).symm ▸ bound⟩

theorem owner_change (out : Result) (factor : ℝ≥0)
    (same : out.reference=HostReference.compile g factor included)
    (positive : ∀ i,0<(es i).cost) (params : Parameters)
    (dist : Fin n → ℝ≥0) (metric : ∀ v, IsDistance (graph es) s v (dist v))
    (site : Nat → Fin n) (w c : Nat → ℝ≥0) {last : Nat}
    (rows : ∀ i<last, Step g params (detours (ReferenceOwners.compileDetours out positive)) dist
      (site i) (site (i+1)) (w i) (c i)) :
    OwnerChange g params dist (physicalJ out params.eta positive) site c last := by
  exact RadialWidePeak.owner_change_of_paths g positive params
    (detours (ReferenceOwners.compileDetours out positive)) (physicalJ out params.eta positive) (owner out)
    (ReferenceDetourLedger.native_paid out factor same positive params) (host_arm out params.eta positive)
    dist metric site w c rows

section Native

variable (prep : OriginalMarks.Prepared es s k) (positive : ∀ i,0<(es i).cost)
  (hk : 0<k) (d : Nat) (hd : 0<d) (G A M : ℝ≥0) (H₀ : ℝ)
  (scale : ℝ≥0 → ℝ≥0)

set_option quotPrecheck false
local notation "geom" => HardeningPipeline.geometry prep positive hk d hd G A M scale
local notation "input" => NativeGrouping.hardeningInput (HardeningPipeline.edges es) (geom).stage.old.label k d hd G A M H₀

def reference (factor : ℝ≥0) (connected : TruncatedPrim.Connected (TruncatedPrim.tagged es)) :=
  ReferencePivots.compile geom factor positive
    (fun v marked => HostReference.geometry_old_hard prep positive hk d hd G A M scale v marked)
    connected

/-- Both conditions on original-ID radial transitions are derived from
the actual reference compiler. Only the fine arm estimates, numerical
parameters, and protected word remain outside this theorem. -/
theorem compiled_no_peak (factor : ℝ≥0) (connected : TruncatedPrim.Connected (TruncatedPrim.tagged es))
    (cn : (input).Constants) (large : 512≤H₀) (ratio : ∀ q, (scale q : ℝ)=(q : ℝ)/(2*H₀))
    (params : Parameters) (strong : 24≤params.strong) (strongCap : params.strong≤G)
    (comparability : 25≤params.comparable) (compareCap : (params.comparable:ℝ)≤H₀)
    (smallEta : (params.eta:ℝ)*(12*((2*d:Nat):ℝ))≤3/64)
    (D : ℝ≥0) (one : 1≤D) (arms r0 : Vector ℝ≥0 n)
    (approximates : let out := reference prep positive hk d hd G A M scale factor connected
      let J := physicalJ out params.eta positive
      ∀ q,J q≤arms.get q ∧ arms.get q≤D*J q)
    (dist : Fin n → ℝ≥0) (metric : ∀ v, IsDistance (graph es) s v (dist v))
    (site : Nat → Fin n) (w c : Nat → ℝ≥0) {last : Nat}
    (rows : let out := reference prep positive hk d hd G A M scale factor connected
      let costs := detours (ReferenceOwners.compileDetours out positive)
      ∀ i<last,Step geom params costs dist (site i) (site (i+1)) (w i) (c i)) :
    let out := reference prep positive hk d hd G A M scale factor connected
    let costs := detours (ReferenceOwners.compileDetours out positive)
    let compiled := NativeRadialSCC.compileBudgets geom params costs arms r0 D
    let F := (2+params.eta)*NativeRadialAttenuation.pathFactor d params+1
    MultiGrid.NoPeak (fun x => (compiled.prices.envelope.get (site x):ℝ)) (200*(D:ℝ)*(F:ℝ)) last := by
  intro out costs compiled F
  exact RadialWidePeak.native_no_peak prep positive hk d hd G A M H₀ scale cn large ratio
    params costs (physicalJ out params.eta positive)
    (ReferenceRadialNamed.native_named out factor rfl positive params)
    strong strongCap comparability compareCap smallEta D one arms r0 approximates
    dist metric site w c rows (owner_change out factor rfl positive params dist metric site w c rows)

end Native

end UndirectedSSSP.ReferenceRadialPipeline

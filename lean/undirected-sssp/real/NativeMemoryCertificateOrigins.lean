import NativeGraftOrigins
import NativeCertificateCopyGaps

/-! A concrete original-certificate address for each live memory copy.
The lookup follows its occupied old fiber, before either relocation.
Native and companion memory lanes retain the same genuine physical
host and phase, including receipt and gate-clone aliases. -/

noncomputable section
set_option maxHeartbeats 2000000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryCertificateOrigins
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex role)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeMemoryCopies (drop)
open NativeOldRegistration (base)
open NativeClockGaps (Anchors Leg)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {b : Bank q limit p index ε}
  {f : Forest b} {d : Directory b f} {fees : Fees q ε}
variable (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε)
local notation "D" => out.forest eps
local notation "H" => NativeMemoryJobs.Handle q (D)
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "pts" => NativeCappedMemory.anchors q (P) (D)

def location (a : H) := NativeMarkedFiberJobs.location (D).count (D).names (D).fallback (drop a)

def raw (a : H) : Option (Vertex q) :=
  let loc := location out eps a
  NativeGraftOrigins.origin out eps loc.tree loc.site

def defaultVertex : Vertex q := ⟨0,by have h := q.source.isLt;omega⟩

def origin (a : H) := NativeShadowGroups.embed q ((raw out eps a).getD (defaultVertex (q:=q)))

theorem found (a : H) (live : NativeMemoryJobs.enabled q (P) (D) a=true) :
    ∃v,raw out eps a=some v ∧ base (role q v)=base a.role := by
  have active := (Bool.and_eq_true_iff.mp live).1
  have mark := (NativeMarkedFiberJobs.actual_mark (D).names (D).count (D).fallback (drop a) active).2
  obtain ⟨old,named,tag⟩ := Option.map_eq_some_iff.mp mark
  obtain ⟨v,got,exact_⟩ := NativeGraftOrigins.found out eps _ _ old named
  exact ⟨v,got,(congrArg base exact_).trans tag⟩

theorem base_phase (a : NativeRoles.Address q.addresses.size) :
    NativePlanningMetric.sigma q (base a)=NativePlanningMetric.sigma q a := by
  obtain ⟨v,r⟩ := a
  cases r <;> rfl

theorem projection (a : H) (live : NativeMemoryJobs.enabled q (P) (D) a=true) :
    (NativePlanningLegs.points q).site (origin out eps a)=(pts).site a ∧
      (NativePlanningLegs.points q).offset (origin out eps a)=(pts).offset a := by
  obtain ⟨v,stored,tag⟩ := found out eps a live
  have sourceSite := congrArg (fun z : NativeRoles.Address q.addresses.size => z.site) tag
  have site : (role q v).site=a.site := sourceSite
  have phase : NativePlanningMetric.sigma q (role q v)=NativePlanningMetric.sigma q a.role := by
    rw [←base_phase (role q v),tag,base_phase]
  have exact_ := NativePlanningLegs.at_target q v
  have physical := NativeCappedMemory.projection q (D) a
  simp only [origin,stored,Option.getD_some]
  refine ⟨?_,?_⟩
  · rw [exact_.1,physical.1]
    exact congrArg (fun x => ((NativeRoles.table (NativeGroupedSolve.geometry q (P))).get x).host) site
  · rw [exact_.2,physical.2,phase]

variable {G : OriginalOutput.Graph (Fin q.addresses.size) ℝ≥0 J}

def lower {a c : H} (left : NativeMemoryJobs.enabled q (P) (D) a=true)
    (right : NativeMemoryJobs.enabled q (P) (D) c=true)
    (path : Leg G (NativeCertificateCopyGaps.pointsAt (origin out eps) (NativePlanningLegs.points q)) a c) :
    Leg G (pts) a c where
  horizontal := path.horizontal
  path := by
    have given := path.path
    change NativeClockGaps.Route G (NativePlanningLegs.points q |>.site (origin out eps a))
      (NativePlanningLegs.points q |>.site (origin out eps c)) path.horizontal at given
    rwa [(projection out eps a left).1,(projection out eps c right).1] at given
  vertical := path.vertical
  shift := by
    have given := path.shift
    change |(NativePlanningLegs.points q).offset (origin out eps c)-
      (NativePlanningLegs.points q).offset (origin out eps a)|≤(path.vertical:ℝ) at given
    rwa [(projection out eps a left).2,(projection out eps c right).2] at given

theorem cost {a c : H} (left : NativeMemoryJobs.enabled q (P) (D) a=true)
    (right : NativeMemoryJobs.enabled q (P) (D) c=true)
    (path : Leg G (NativeCertificateCopyGaps.pointsAt (origin out eps) (NativePlanningLegs.points q)) a c) :
    (lower out eps left right path).cost=path.cost := rfl

end UndirectedSSSP.NativeMemoryCertificateOrigins

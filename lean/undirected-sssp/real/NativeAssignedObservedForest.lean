import NativeAssignedRootMemory

/-! Replay the complete assigned forest in root order. A root runs only
when it has a resident callback and the incoming physical book enables
it. Each successor receives the book written by the preceding real kernel. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativeAssignedObservedForest
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeMemoryJobs (capacity Handle)
open NativeRetimeMixedService (Offer adjacent buckets)
open NativeAssignedMixedRouting (quotes metric)
open NativePhysicalReserveTable (spare reserve)
open NativeMixedFrameBoundaries (bridges packets packetCost)
open NativeSoftBodyPacketSites (Packet)
open NativeAdjacentAllowance (bill)
open OrderedCuts (rank)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0} {f : Forest (NativeGraftPhysicalRouter.canonical q limit ε)}
  {d : Directory _ f} {fees : Fees q ε} (out : NativeMemoryGraft.Output f d fees) (eps : 0<ε) (C : Nat) (cp : 0<C)
  (δ : ℝ≥0) (η : ℝ)
local notation "D" => NativePreplacementGraft.build C cp out eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q P)
local notation "micro" => NativeMemoryRegistration.micro q
local notation "np" => NativeMemoryRegistration.micro_positive q
local notation "good" => NativeAssignedCalibratedJobs.roots out eps C cp
local notation "large" => NativeAssignedCalibratedJobs.guard_ok q.addresses.size
local notation "seed" => (0 : Fin (capacity q D))
local notation "first" => NativeAssignedRegularExecution.family q P D δ seed good δ.coe_nonneg large (fun _ => 0) (fun _ => 0)
local notation "frame" => NativeAssignedPromotedJobs.frames q P D δ seed good δ.coe_nonneg large η micro
local notation "Y" => NativeAssignedPromotedJobs.family q P D δ seed good δ.coe_nonneg large η micro np
local notation "label" => NativeFiberJobs.handle Y T
local notation "base" => NativeAssignedPromotedSourceBills.quote out eps C cp
local notation "rosterProgram" => NativeAssignedCalibratedJobs.program out eps C cp δ η
local notation "source" => (rosterProgram).source
local notation "offers" => NativeAssignedPhysicalOffers.inventory out eps C cp δ η
local notation "qts" => quotes Y T source base offers
local notation "dist" => metric Y T source base offers
local notation "fare" => fun a b => (adjacent base (buckets offers) a b).amount
open ClosedPhysicalRoot (Book)
local notation "H" => Handle q D
local notation "pool" => List.finRange f.roots.size
local notation "office" => NativeFiberJobs.bank Y T
local notation "credit" => NativeAssignedOuterForest.credit out eps C cp δ η
local notation "config" => NativeAssignedPhysicalOffers.compile out eps C cp δ η

structure Entry where
  root : Fin f.roots.size
  sites : WindowExhaustion.Sites H
  registered : office root=some sites
  before : Book H H
  active : GraphForest.rootEnabled (rosterProgram).seeds before root.val=true

local notation "E" => Entry out eps C cp δ η
local notation "executeAt" => NativeAssignedRootMemory.execute out eps C cp δ η
local notation "probesAt" => NativeAssignedRootMemory.failed out eps C cp δ η

/-- Every entered cohort has a corresponding job in the actual calibrated
layout, with the same original tree and the same physical source extremum. -/
theorem listed (e : E) :
    ∃j∈(rosterProgram).jobs,j.root=e.root ∧ j.original.tree=(Y).trees e.root.val ∧
      j.original.handles=e.sites ∧
      ∀before, j.original.quote before=(NativeAssignedRootMemory.job out eps C cp δ η e.root e.sites e.registered).quote before := by
  let slot := NativeMemoryCopies.pack seed 0
  let raw := NativeFiberJobs.raw q P Y δ slot
  let baseJob := NativeFiberJobs.treeJob Y T source e.root e.sites e.registered
  have atRoot : baseJob∈raw.jobs := List.mem_filterMap.mpr ⟨e.root,List.mem_finRange _,
    (NativeFiberJobs.shape ..).mpr ⟨e.sites,e.registered,rfl⟩⟩
  let record : {j // j∈raw.jobs} := ⟨baseJob,atRoot⟩
  refine ⟨NativeCopiedCalibration.gridJob raw baseJob (NativeFiberJobs.positive q P Y δ slot _ atRoot),
    ?_,rfl,rfl,rfl,fun _ => rfl⟩
  exact List.mem_map_of_mem (f:=fun z : {j // j∈raw.jobs} => NativeCopiedCalibration.gridJob raw z.val
    (NativeFiberJobs.positive q P Y δ slot _ z.property)) (List.mem_attach raw.jobs record)

def after (e : E) : Book H H := (executeAt e.root e.sites e.registered e.before).1.store.machine.body
def probes (e : E) := probesAt e.root e.sites e.registered e.before

def entry (i : Fin f.roots.size) (before : Book H H) : Option E :=
  if active : GraphForest.rootEnabled (rosterProgram).seeds before i.val then
    match registered : office i with
    | none => none
    | some sites => some ⟨i,sites,registered,before,active⟩
  else none

theorem entry_root {i : Fin f.roots.size} {b : Book H H} {e : E} (hit : entry out eps C cp δ η i b=some e) :
    e.root=i ∧ e.before=b := by
  unfold entry at hit
  split at hit
  · split at hit
    · contradiction
    · cases Option.some.inj hit; exact ⟨rfl,rfl⟩
  · contradiction

def run : List (Fin f.roots.size) → Book H H → Book H H × List E
  | [],before => (before,[])
  | i::tail,before =>
    match entry out eps C cp δ η i before with
    | none => run tail before
    | some e =>
      let rest := run tail (after out eps C cp δ η e)
      (rest.1,e::rest.2)

def actual := run out eps C cp δ η pool (GraphForest.initial (A:=H) source)
def failures := (((actual out eps C cp δ η).2).map (probes out eps C cp δ η)).sum

private theorem credit_nonneg (i : Fin f.roots.size) : 0≤credit i := by
  exact NativeAssignedRootMemory.credit_nonneg out eps C cp δ η i

theorem opened (xs : List (Fin f.roots.size)) (b : Book H H) :
    ((((run out eps C cp δ η xs b).2).map (probes out eps C cp δ η)).sum:ℝ)≤(xs.map credit).sum := by
  induction xs generalizing b with
  | nil => simp [run]
  | cons i xs ih =>
    cases hit : entry out eps C cp δ η i b with
    | none =>
      simp only [run,hit,List.map_cons,List.sum_cons]
      exact (ih b).trans (le_add_of_nonneg_left (credit_nonneg out eps C cp δ η i))
    | some e =>
      have eq := (entry_root out eps C cp δ η hit).1
      have measured := NativeAssignedRootMemory.root out eps C cp δ η e.root e.sites e.registered e.before
      change (probes out eps C cp δ η e:ℝ)≤credit e.root at measured
      rw [eq] at measured
      simp only [run,hit,List.map_cons,List.sum_cons,Nat.cast_add]
      exact add_le_add measured (ih _)

theorem sound (xs : List (Fin f.roots.size)) (b : Book H H)
    (valid : PhysicalBusiness.Sound G q.source NativeCopiedRows.Copy.site b.physical) :
    PhysicalBusiness.Sound G q.source NativeCopiedRows.Copy.site (run out eps C cp δ η xs b).1.physical ∧
    ∀e∈(run out eps C cp δ η xs b).2,PhysicalBusiness.Sound G q.source NativeCopiedRows.Copy.site e.before.physical := by
  induction xs generalizing b with
  | nil => exact ⟨valid,fun _ no => by cases no⟩
  | cons i xs ih =>
    cases hit : entry out eps C cp δ η i b with
    | none => simpa only [run,hit] using ih b valid
    | some e =>
      have same := (entry_root out eps C cp δ η hit).2
      have prior : PhysicalBusiness.Sound G q.source NativeCopiedRows.Copy.site e.before.physical := same ▸ valid
      have next := (NativeAssignedRootMemory.archive out eps C cp δ η e.root e.sites e.registered e.before prior).sound
      obtain ⟨last,all⟩ := ih (after out eps C cp δ η e) next
      simp only [run,hit,List.mem_cons]
      exact ⟨last,fun a found => found.elim (fun eq => eq ▸ prior) (all a)⟩

theorem run_sound : PhysicalBusiness.Sound G q.source NativeCopiedRows.Copy.site (actual out eps C cp δ η).1.physical :=
  (sound out eps C cp δ η pool _ (PhysicalBusiness.initial_sound G q.source NativeCopiedRows.Copy.site source rfl)).1

variable (q0 : mask.Quotient) (limit0 : Nat) (ε0 : ℝ≥0) (eps0 : 0<ε0)
local notation "F" => NativeGraftedClocks.run q0 limit0 ε0
local notation "built" => NativeMemoryGraft.compile F (NativeGraftedNames.build F) (NativeMemoryGraft.prices q0 ε0)

theorem input : (failures built eps0 C cp δ η:ℝ)≤
    70*((95872*q0.addresses.size:Nat):ℝ)+48*(((List.finRange (F).roots.size).map
      (NativeAssignedOwnedForest.roads built eps0 C cp δ η)).sum+
      4*NativeAssignedHostLedger.congestion built eps0 C cp δ η*
        ((3+4*(C:ℝ)*(1+335/(ε0:ℝ)))*(129*q0.addresses.size:Nat))) := by
  exact (opened built eps0 C cp δ η _ _).trans (NativeAssignedHostLedger.input C cp δ η q0 limit0 ε0 eps0)

end UndirectedSSSP.NativeAssignedObservedForest

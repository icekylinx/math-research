import NativeQuotedProgramBudget
import NativeQuotedForestAgenda
import NativeRetimeMixedService
import NativeRetimeForestAllowance

/-! Count the all-depth failures of the roots actually entered by the
mixed-itinerary execution. The source of every charge is the program
compiled with that root's retained prefix tape. Skipped roots contribute
no failures, and the trace uses each registered occurrence at most once. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeMixedForestBudget
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
open NativeRetimeMixedService (Offer)
open NativeCappedRootAgenda (Trace)
open NativeQuotedForestEntries (Entry)
open ClosedPhysicalRoot (Book)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {source : Fin n} {mask : SourceMask es source}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ η : ℝ)
  (slot : Fin (capacity q D))
variable (offers : List (Offer (OriginalRows.graph (HardeningPipeline.edges q.numerical))
  (NativeCappedMemory.anchors q p D)))
local notation "H" => Handle q D
local notation "L" => NativeMemoryRegistration.raw q p D δ η slot
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count

def routing : NativeQuotedRouting.Family q p D δ η slot :=
  let ready := NativeRetimeMixedService.prepare q p D δ η slot offers
  let index := fun a : H => ready.slots.get a.index
  let base := NativeMemoryPhysicalRoutes.quotes q p D
  fun j _ => NativeRetimeMixedService.reader (ready.rows.get j.root) index base

theorem routing_at (j : J) (listed : j∈(L).jobs) :
    routing q p D δ η slot offers j listed=
      NativeRetimeMixedService.quotes q p D δ η slot offers j := rfl

def bill (j : J) : ℝ :=
  NativeAdjacentAllowance.bill
    (fun a b => (NativeRetimeMixedService.quotes q p D δ η slot offers j a b).amount)
    j.original.tree j.original.location.handle

def cost (j : J) : ℝ :=
  70*(OrderedCuts.rank.lpack j.original.tree:ℝ)+48*bill q p D δ η slot offers j

theorem root (j : J) (listed : j∈(L).jobs) (before : Book H H) :
    (NativeQuotedProbeBound.failed q p D δ η slot
      (NativeRetimeMixedService.quotes q p D δ η slot offers j) j listed before:ℝ)≤
      cost q p D δ η slot offers j := by
  let quotes := NativeRetimeMixedService.quotes q p D δ η slot offers j
  let dist := NativeRetimeMixedService.metric q p D δ η slot offers j
  have triangle : ∀a b c,dist a c≤dist a b+dist b c := NativeRetimeMixedService.triangle _ _
  have agrees := NativeRetimeMixedService.agrees q p D δ η slot offers j listed
  have probes := NativeQuotedProgramBudget.failed q p D δ η slot quotes j listed dist triangle agrees before
  have reserve := NativeAdjacentAllowance.actual (fun a b => (quotes a b).amount)
    j.original.tree (NativeClockMemory.positive q p D δ η slot j listed)
    (NativeQuotedMemoryService.hierarchy q p D δ η slot j listed) j.original.location.handle
  change NativeQuotedProgramBudget.allowance q p D δ η slot quotes j listed≤
    11*(OrderedCuts.rank.lpack j.original.tree:ℝ)+8*bill q p D δ η slot offers j at reserve
  unfold cost
  linarith only [probes,reserve]

local notation "R" => routing q p D δ η slot offers

def entry (e : Entry q p D δ η slot R) : Nat :=
  NativeQuotedProbeBound.failed q p D δ η slot
    (NativeRetimeMixedService.quotes q p D δ η slot offers e.job) e.job e.listed e.before

private theorem trace {js first log last}
    (tr : Trace (NativeQuotedForestAgenda.spec q p D δ η slot R) (L).seeds js first log last)
    (registered : ∀j∈js,j∈(L).jobs) :
    (log.map (fun e => (entry q p D δ η slot offers e:ℝ))).sum≤
      (js.map (cost q p D δ η slot offers)).sum := by
  induction tr with
  | nil => simp
  | skip j _ next ih =>
    have tail := ih (fun a ha => registered a (List.mem_cons_of_mem _ ha))
    have paid := root q p D δ η slot offers j (registered j List.mem_cons_self) (GraphForest.initial (L).source)
    have nonnegative : 0≤cost q p D δ η slot offers j := (Nat.cast_nonneg _).trans paid
    simpa only [List.map_cons,List.sum_cons] using tail.trans (le_add_of_nonneg_left nonnegative)
  | step e next ih =>
    have tail := ih (fun a ha => registered a (List.mem_cons_of_mem _ ha))
    have paid := root q p D δ η slot offers e.job e.listed e.before
    exact add_le_add paid tail

def failed (compare : DecidableLE ℝ) : Nat :=
  ((NativeQuotedForestAgenda.run q p D δ η slot R compare).opened.map (entry q p D δ η slot offers)).sum

private theorem castSum {A : Type*} (xs : List A) (f : A→Nat) :
    (xs.map (fun a => (f a:ℝ))).sum=((xs.map f).sum:ℝ) := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih]

theorem charged (compare : DecidableLE ℝ) :
    (failed q p D δ η slot offers compare:ℝ)≤
      70*((L).jobs.map (fun j => (OrderedCuts.rank.lpack j.original.tree:ℝ))).sum+
      48*((L).jobs.map (bill q p D δ η slot offers)).sum := by
  have counted := trace q p D δ η slot offers
    (NativeQuotedForestAgenda.run q p D δ η slot R compare).trace (fun _ h => h)
  rw [castSum] at counted
  have total (js : List J) : (js.map (cost q p D δ η slot offers)).sum=
      70*(js.map (fun j => (OrderedCuts.rank.lpack j.original.tree:ℝ))).sum+
      48*(js.map (bill q p D δ η slot offers)).sum := by
    induction js with
    | nil => simp
    | cons j js ih => simp only [List.map_cons,List.sum_cons,ih,cost];ring
  exact counted.trans_eq (total _)

theorem bounded (compare : DecidableLE ℝ) (size : Nat)
    (volume : ((List.range D.count).map (fun i => OrderedCuts.rank.lpack
      (NativeMemoryJobs.trees q p D δ η (NativeMemoryRegistration.micro q) i))).sum≤size) :
    (failed q p D δ η slot offers compare:ℝ)≤
      70*(size:ℝ)+48*((L).jobs.map (bill q p D δ η slot offers)).sum := by
  have charged := charged q p D δ η slot offers compare
  rw [castSum] at charged
  have population := (NativeRetimeForestAllowance.leaves q p D δ η slot).trans volume
  exact charged.trans (add_le_add
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr population) (by norm_num : (0:ℝ)≤70)) le_rfl)

theorem actual (limit : Nat) (ε : ℝ≥0) (positive : 0<ε)
    (slot : Fin (capacity q (NativeMemoryGraft.run q limit ε positive)))
    (offers : List (Offer (OriginalRows.graph (HardeningPipeline.edges q.numerical))
      (NativeCappedMemory.anchors q p (NativeMemoryGraft.run q limit ε positive))))
    (compare : DecidableLE ℝ) :
    let D := NativeMemoryGraft.run q limit ε positive
    (failed q p D δ η slot offers compare:ℝ)≤70*((104576*q.addresses.size:Nat):ℝ)+
      48*((NativeMemoryRegistration.raw q p D δ η slot).jobs.map (bill q p D δ η slot offers)).sum := by
  intro D
  exact bounded q p D δ η slot offers compare _
    (NativeMemoryTreeVolume.actual q p limit ε positive δ η (NativeMemoryRegistration.micro q))

end UndirectedSSSP.NativeMixedForestBudget

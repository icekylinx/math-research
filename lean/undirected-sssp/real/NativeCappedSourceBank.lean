import NativeCappedMemoryScalarFlow
import NativeCappedMemoryPurchase
import NativeCopiedBoundary

import NativeCappedForestBootQuotes
import NativeCappedMemoryGate
import NativeGraftSource

/-! Seeded source-bank preservation and the genuine zero-key callback in the capped executable. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2300000
namespace UndirectedSSSP.NativeCappedSourceBank
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeMemoryRegistration (raw micro)
open NativeCappedMemoryForest (Entry Seen run Trace task)
open NativeCopiedRows (Copy)
open ClosedPhysicalRoot (Book)
open NativeOldRegistration (test)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
variable {q : mask.Quotient} {p : Parameters} {D : Forest q.addresses.size} {δ ε : ℝ} {slot : Fin (capacity q D)}
local notation "L" => raw q p D δ ε slot
local notation "H" => Handle q D
local notation "E" => Entry q p D δ ε slot
local notation "R" => NativeCopiedReceipts.compiled L
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "Truth" => DirectReceipts.Honest G q.source Copy.site
local notation "code_" => NativeMemoryPhysicalProgram.compile q p D δ ε slot
local notation "point" => NativeMemoryJobs.clock q p D δ ε (micro q)

variable (P : Book (Handle q D) (Handle q D)→Prop)
variable (keeps : ∀e : Entry q p D δ ε slot,∀cuts a z b,P b→P (ClosedPhysicalRoot.work e.job.original.location.ports
  (NativeCopiedReceipts.compiled (raw q p D δ ε slot)) cuts a z b).1)
include keeps in
theorem retains (e : E) (valid : P e.before) : P e.after := by
  let j := task q p D δ ε slot e.job e.listed (code_ e.job e.listed).geometry.reserve
  let start := NativeColdPhysical.mount (NativeColdMount.slots q p D δ ε slot e.job e.listed) (j.initial e.before)
  have law := NativeCappedBookExecution.run (NativeColdMount.slots q p D δ ε slot e.job e.listed)
    (code_ e.job e.listed).code.leaders j.location R P (keeps e)
    _ (code_ e.job e.listed).code.program ⟨none,.root (j.opening e.before) (j.cap e.before)⟩ ⟨id,id⟩
    (NativeColdProgram.fresh _ (code_ e.job e.listed).code.program (j.opening e.before)) start valid
  unfold Entry.after;rw [e.entered];exact law

variable {js : List (NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count)}
  {start final_ : Book (Handle q D) (Handle q D)} {log : List (Entry q p D δ ε slot)}
include keeps in
theorem trace (tr : Trace q p D δ ε slot js start log final_) (init : P start) : P final_ := by
  induction tr with
  | nil => exact init
  | skip _ _ _ ih => exact ih init
  | step e _ ih => exact ih (retains P keeps e init)

variable (q p D δ ε slot)
theorem source_read (compare : DecidableLE ℝ) :
    ∀sample∈(run q p D δ ε slot compare).book.samples,sample.2.direct (L).source=some 0 := by
  let rows := NativeCopiedReceipts.compiled L
  let covered := fun snapshot : PhysicalBusiness.Body H =>
    DirectReceipts.Covers snapshot (L).source .direct 0
  let P := fun b : Book H H =>
    covered b.physical ∧ ∀ sample ∈ b.samples, covered sample.2
  have seed : P (GraphForest.initial (L).source) := by
    exact ⟨⟨0,by simp [ExteriorWrites.slot,GraphForest.initial,PhysicalBusiness.initial,RawRetirement.write,
      RawRetirement.improved],le_rfl⟩,fun _ h => by contradiction⟩
  have kept := trace P (fun e cuts a z b old => ?_) (run q p D δ ε slot compare).trace seed
  · intro sample found
    obtain ⟨z,read,le⟩ := kept.2 sample found
    exact le_antisymm le (show 0≤z from bot_le) ▸ read
  · let ports := e.job.original.location.ports
    let f := ClosedPhysicalRoot.event ports a z b.next
    let snap := rows.passive (ClosedPhysicalRoot.gate ports cuts) f b.physical
    constructor
    · exact ExteriorWrites.sends_keep f snap (fun t => cuts (ports.destination t)) rows.batches (snap,[]) (L).source .direct 0 old.1
    · intro sample member
      change sample∈(f,snap)::b.samples at member
      rcases List.mem_cons.mp member with rfl|previous
      · exact old.1
      · exact old.2 _ previous

open NativeGraftPassivePrices (delta epsilon positive)
open NativeGroupedSolve (geometry)
variable (limit : NativeGraftWords.ServiceForest) (compare : DecidableLE ℝ)
local notation "P0" => NativeRadialCompiler.parameters q.addresses.size
local notation "G0" => geometry q P0
local notation "F" => NativeGraftWords.forest q limit delta positive
local notation "actual" => raw q P0 F delta epsilon 0
local notation "zero" => (0 : Fin (capacity q F))
local notation "cap" => capacity q F

theorem source :
    ∃x : Seen q P0 F delta epsilon 0 compare (actual).source, x.record.2.direct (actual).source=some 0 ∧ x.record.1.key=0 := by
  let a : Copy q.addresses.size cap := ⟨⟨q.source,.hard⟩,zero⟩
  have occupied := NativeGraftWords.occupied q limit delta positive a.role
  have live : NativeMarkedFiberJobs.live (F).count (F).names a=true := decide_eq_true occupied
  have enabled := (NativeMemoryCopies.native_live G0 (NativeMemoryRegistration.prior q P0 F delta zero).placement
    (NativeMemoryJobs.scope q P0 F delta epsilon) a live).1
  have on : (actual).placement.live (actual).source=true := enabled
  have marked : ((NativeRoles.table G0).get q.source).hard=true := by
    rw [NativeRoles.table_read]
    exact HardeningPipeline.source_hard (NativeGroupedSolve.prepared q P0) (NativeGroupedSolve.positive q)
      (P0).blockPositive (P0).half (P0).halfPositive (P0).candidate (P0).comparable (P0).guard
  have real : NativeBaseJobs.real (NativeRoles.table G0) (actual).source.role=true := by
    change NativeBaseJobs.real (NativeRoles.table G0) a.role=true
    simp [a,NativeBaseJobs.real,NativeRoles.Role.real,NativeRoles.available,marked]
  have hot : GraphForest.rootEnabled (actual).seeds (run q P0 F delta epsilon 0 compare).book ((actual).placement.root (actual).source)=true :=
    (GraphActivation.enabled_iff ..).mpr (.inl List.mem_cons_self)
  obtain ⟨x⟩ := NativeCappedMemoryForest.seen_live q P0 F delta epsilon 0 compare _ on real hot
  have upper := x.force_upper
  change x.record.1.key≤((NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q P0)).get q.source:ℝ) at upper
  rw [NativeCopiedCalibration.upper_source,NNReal.coe_zero] at upper
  have floor := NativeCappedMemoryGate.lower q P0 F delta epsilon zero compare _ x
  change (NativeRoles.baselines G0 (NativeCopiedBoundary.label q) (NativeCopiedBoundary.metric q)).baseline
    (⟨q.source,.hard⟩ : NativeRoles.Address q.addresses.size).index.val≤_ at floor
  simp only [RoleBaselines.Model.baseline,NativeRoles.baselines,NativeRoles.Address.decode_index] at floor
  change ((NativeCopiedBoundary.label q q.source : ℝ≥0):ℝ)≤_ at floor
  have atSource := (NativeCopiedBoundary.potential q).source
  rw [atSource,NNReal.coe_zero] at floor
  exact ⟨x,source_read q P0 F delta epsilon 0 compare _ x.logged.sample,le_antisymm upper floor⟩

end UndirectedSSSP.NativeCappedSourceBank

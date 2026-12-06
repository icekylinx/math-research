import NativeFiberRelocation

/-! The finite old forest now builds the actual source-seeded multi-root
executor. A single common copy for all protected words supplies actual
numbered writes, scalar rows and host wakes in that same executor. Its
source slot is computed from old source slot zero before the run. -/

noncomputable section
set_option maxHeartbeats 1000000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeFiberExecution
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeRoles (Address)
open NativeOldRegistration (Rows InstalledAt Demand)
open NativeOldFibers (Marks fiber)
open NativeFiberRelocation (old physical extra extra' anchors tags' fallback' relocate exact_slot)
open NativeCopiedRows (Copy)
open NativeCappedForest (ClockTree)
open OrderedCuts (Location)
open CompleteNativeGrid (PositiveWidths)

variable {n m count : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
variable (q : mask.Quotient) (p : Parameters) {outer : Nat → ClockTree} (tags : Marks q.addresses.size outer)
  (fallback : Location outer) (ε ceiling : ℝ)
local notation "G" => geometry q p
local notation "data" => NativeRoles.table G
local notation "N" => q.addresses.size
local notation "O" => old tags count fallback
local notation "F" => physical G ε p.guard tags ceiling count fallback
local notation "A" => anchors G ε p.guard tags ceiling
local notation "M" => tags' G ε p.guard tags ceiling
local notation "defLoc" => fallback' G ε p.guard tags ceiling fallback
local notation "K" => extra' G ε p.guard tags ceiling count+1

variable (ep : 0<ε) (large : 1≤p.guard) (cp : 0<ceiling) (widths : ∀ i : Fin count, PositiveWidths (outer i.val))
  (scope : Copy q.addresses.size (extra' (geometry q p) ε p.guard tags ceiling count+1) → Nat)
  (bottom : Copy q.addresses.size (extra' (geometry q p) ε p.guard tags ceiling count+1) → ℝ)

include ep large cp widths in
private theorem positive (i : Fin count) : PositiveWidths (NativeFiberGatePrices.forest G ε p.guard tags ceiling i.val) :=
  NativeFiberRefinement.physical_positive _ _ (widths i) (fun _ =>
    NativeFiberGatePrices.positive G ε p.guard ceiling cp (NativeGroupedSolve.positive q) ep large _)

abbrev family := NativeMarkedFiberJobs.family data count A defLoc scope bottom
  (positive q p tags ε ceiling ep large cp widths)

abbrev start : Address N := ⟨q.source,.hard⟩
abbrev startSlot (count : Nat) := relocate G ε p.guard tags ceiling count fallback (start q) 0

def program := NativeFiberJobs.layout q p (family q p tags fallback ε ceiling ep large cp widths scope bottom) ε
  (startSlot q p tags fallback ε ceiling count)

local notation "X" => family q p tags fallback ε ceiling ep large cp widths scope bottom
local notation "L" => program q p tags fallback ε ceiling ep large cp widths scope bottom

theorem ordered : NativeCopiedAdmission.Ordered L := NativeFiberJobs.ordered ..
theorem routing : NativeCopiedProxyTimes.Routing L := NativeFiberJobs.routing ..
theorem root_count : (L).jobs.length≤count := NativeFiberJobs.root_count ..

theorem covers (a : Copy N K) (active : (L).placement.live a=true) (present : NativeBaseJobs.real data a.role=true) :
    NativeCopiedAdmission.Covers L a :=
  NativeMarkedFiberJobs.covers_at q p count A defLoc scope bottom _ ε (startSlot q p tags fallback ε ceiling count) a active present

/-- The actual source root is initially enabled, and its physical
callback reads the zero at the relocated hard source slot. -/
theorem source (compare : DecidableLE ℝ) (occupied : 0<(fiber count tags (start q)).size) :
    ∃ x : NativeCopiedAdmission.Seen L (L).source, x.record.2.direct (L).source=some 0 := by
  have atSource := (exact_slot G ε p.guard tags ceiling count fallback (start q) 0 occupied).1
  have active : (L).placement.live (L).source=true := decide_eq_true atSource
  have marked : ((data).get q.source).hard=true := by
    rw [NativeRoles.table_read]
    exact HardeningPipeline.source_hard (NativeGroupedSolve.prepared q p) (NativeGroupedSolve.positive q) p.blockPositive p.half
      p.halfPositive p.candidate p.comparable p.guard
  have real : NativeBaseJobs.real data (L).source.role=true := by
    change NativeBaseJobs.real data (start q)=true
    simp [NativeBaseJobs.real,NativeRoles.Role.real,NativeRoles.available,marked]
  have enabled : GraphForest.rootEnabled (L).seeds (NativeCopiedAdmission.native L).book ((L).placement.root (L).source)=true :=
    (GraphActivation.enabled_iff ..).mpr (.inl (List.mem_singleton_self _))
  obtain ⟨x⟩ := NativeCopiedAdmission.seen L (ordered ..) (L).source (covers q p tags fallback ε ceiling ep large cp widths scope bottom (L).source active real) enabled
  exact ⟨x,(NativeCopiedReceipts.source_read compare L).2 _ (x.sampled compare)⟩

theorem install (pick : Address N → Fin (extra tags count+1)) (e : NativeDemandWords.Request q.numerical)
    (generated : e.Generated p.guard data)
    (fromLive : (pick e.tail).val < (fiber count tags e.tail).size) (toLive : (pick e.head).val < (fiber count tags e.head).size)
    (paid : NativeOldRegistration.test (e.fee ε p.guard data) ((O).location e.tail (pick e.tail)) ((O).location e.head (pick e.head))=true) :
    let newPick := fun a => relocate G ε p.guard tags ceiling count fallback a (pick a)
    InstalledAt F (L).placement ε p.guard data newPick e := by
  intro newPick
  obtain ⟨tailOn,i,tailName,tailAt⟩ := exact_slot G ε p.guard tags ceiling count fallback e.tail (pick e.tail) fromLive
  obtain ⟨headOn,j,headName,headAt⟩ := exact_slot G ε p.guard tags ceiling count fallback e.head (pick e.head) toLive
  apply NativeOldRegistration.installed_at F (L).placement ε p.guard data newPick e generated
  · cases e <;> exact decide_eq_true tailOn
  · cases e <;> exact decide_eq_true headOn
  · change NativeOldRegistration.test _ ((F).location e.tail (relocate G ε p.guard tags ceiling count fallback e.tail (pick e.tail)))
        ((F).location e.head (relocate G ε p.guard tags ceiling count fallback e.head (pick e.head)))=true
    rw [tailAt,headAt]
    exact NativeFiberGatePrices.transport G ε p.guard tags ceiling generated _ _ _ _ i j tailName paid

/-- Full section 8 simultaneous choice followed by section 9 registration
on the real calibrated forest. Co-located roles impose no special row
premise. Only occupied coarse endpoints and the coarse protected-word
lift enter from the wide hierarchy. -/
theorem common (shape : ∀ i, OrderedCuts.Hierarchy (outer i))
    (selected : NativeDemandWords.Request q.numerical → Prop) (generated : ∀ e, selected e → e.Generated p.guard data)
    (occupied : ∀ e, selected e → 0<(fiber count tags e.tail).size ∧ 0<(fiber count tags e.head).size)
    (lifted : ∀ {v} (word : Addresses.Word (Rows O ε p.guard data selected) (start q) v),
      ∃ i≤NativeOldRegistration.capacity O (start q) v, Addresses.Lift 0 word i) :
    ∃ choose : Address N → Fin K, choose (start q)=(L).sourceSlot ∧
      ∀ e, selected e → Nonempty (Addresses.Word (Rows O ε p.guard data selected) (start q) e.tail) →
        InstalledAt F (L).placement ε p.guard data choose e := by
  obtain ⟨pick,initial,bounded,serves⟩ := NativeOldRegistration.common_installed O shape (fun _ => 0) ε p.guard data selected generated (start q) lifted
  let chosen := fun a => relocate G ε p.guard tags ceiling count fallback a (pick a)
  refine ⟨chosen,congrArg (relocate G ε p.guard tags ceiling count fallback (start q)) (Fin.ext initial),?_⟩
  intro e active path
  have live (v : Address N) (marked : 0<(fiber count tags v).size) : (pick v).val < (fiber count tags v).size := by
    have bound := bounded v
    change (pick v).val ≤ (fiber count tags v).size-1 at bound
    omega
  exact install q p tags fallback ε ceiling ep large cp widths scope bottom pick e (generated e active)
    (live e.tail (occupied e active).1) (live e.head (occupied e active).2) (serves e active path).1

end UndirectedSSSP.NativeFiberExecution

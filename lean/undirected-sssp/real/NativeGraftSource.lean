import NativeMemoryProgram

/-! The actual calibrated doubled source is initially enabled, its unique
native callback reads the original zero, and its real scalar key is zero. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftSource
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity)
open NativeMemoryProgram (program)
open NativeCopiedAdmission (Seen jobs)
open NativeCopiedReceipts (compiled)
open NativeGraftPassivePrices (delta epsilon positive)
open NativeCopiedRows (Copy)
open NativeCappedForest (ClockTree)
open NativeRootForest (Job)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "L" => program q p D δ ε slot
local notation "T" => NativeRoles.table (geometry q p)

private theorem force_limit (address : Nat) (z : ℝ) (offers : List ProxyCalendar.Offer) :
    ScalarExecution.current address z offers ≤ z := by
  induction offers with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [ScalarExecution.current]
    split <;> first | exact (min_le_right _ _).trans ih | exact ih

theorem upper (a : Handle q D) (x : Seen L a) : x.record.1.key≤NativeCopiedCalibration.roleForce q p a := by
  have mem := (NativeRootForest.entered (compiled L) (L).seeds (jobs L) (GraphForest.initial (L).source) x.root x.opened).1
  have reading := NativeEntryRelease.reading_archived (compiled L) (L).seeds (jobs L) (GraphForest.initial (L).source)
    x.root x.opened x.sample x.archived
  have fired : x.record.1∈(x.root.job.run (compiled L) x.root.before).fires := by
    change x.record.1∈(x.root.job.run (compiled L) x.root.before).result.2.map NativeSchedule.Reading.event
    rw [←NativeEntryRelease.executed_result (compiled L) (L).seeds (jobs L) (GraphForest.initial (L).source) x.root x.opened]
    exact List.mem_map.mpr ⟨_,reading,rfl⟩
  obtain ⟨j,staged,jobrep⟩ := List.mem_map.mp mem
  have template := (L).templates j staged
  have reps (b : Handle q D) : (x.root.job.location.ports.template b).address=b.index.val := by
    rw [←jobrep,template b]; rfl
  have inj : Function.Injective (fun b => (x.root.job.location.ports.template b).address) := by
    intro u v equal
    change (x.root.job.location.ports.template u).address=(x.root.job.location.ports.template v).address at equal
    rw [reps,reps] at equal
    exact Copy.index_injective (Fin.ext equal)
  have bound := (NativeHostWake.callback_upper (compiled L) x.root.job x.root.before fired a
    (x.address.trans (reps a).symm) inj).trans (force_limit ..)
  have built := NativeMemoryProgram.member q p D δ ε slot mem
  obtain ⟨i,sites,h,grid⟩ := built
  have force : x.root.job.force x.root.before a=NativeCopiedCalibration.roleForce q p a := by rw [grid]; rfl
  rwa [force] at bound

theorem lower (a : Handle q D) (x : Seen L a) :
    (NativeRoles.baselines (geometry q p) (NativeCopiedBoundary.label q) (NativeCopiedBoundary.metric q)).baseline
      a.role.index.val≤x.record.1.key :=
  NativeCopiedCalibration.seen_lower (NativeMemoryRegistration.raw q p D δ ε slot)
    (NativeFiberJobs.positive q p _ δ (NativeMemoryCopies.pack slot 0)) _ (NativeCopiedBoundary.metric q) x

variable (limit : NativeGraftWords.ServiceForest)
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "G" => geometry q P
local notation "F" => NativeGraftWords.forest q limit delta positive
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "cap" => capacity q F
local notation "zero" => (0 : Fin cap)
local notation "actual" => program q P F delta epsilon zero

theorem source (compare : DecidableLE ℝ) :
    ∃x : Seen actual (actual).source, x.record.2.direct (actual).source=some 0 ∧ x.record.1.key=0 := by
  let a : Copy q.addresses.size cap := ⟨⟨q.source,.hard⟩,zero⟩
  have occupied := NativeGraftWords.occupied q limit delta positive a.role
  have live : NativeMarkedFiberJobs.live (F).count (F).names a=true := decide_eq_true occupied
  have enabled := (NativeMemoryCopies.native_live G (NativeMemoryRegistration.prior q P F delta zero).placement
    (NativeMemoryJobs.scope q P F delta epsilon) a live).1
  have on : (actual).placement.live (actual).source=true := enabled
  have marked : ((NativeRoles.table G).get q.source).hard=true := by
    rw [NativeRoles.table_read]
    exact HardeningPipeline.source_hard (NativeGroupedSolve.prepared q P) (NativeGroupedSolve.positive q)
      (P).blockPositive (P).half (P).halfPositive (P).candidate (P).comparable (P).guard
  have real : NativeBaseJobs.real (NativeRoles.table G) (actual).source.role=true := by
    change NativeBaseJobs.real (NativeRoles.table G) a.role=true
    simp [a,NativeBaseJobs.real,NativeRoles.Role.real,NativeRoles.available,marked]
  have seed : GraphForest.rootEnabled (actual).seeds (NativeCopiedAdmission.native actual).book
      ((actual).placement.root (actual).source)=true := (GraphActivation.enabled_iff ..).mpr (.inl (List.mem_singleton_self _))
  obtain ⟨x⟩ := NativeCopiedAdmission.seen actual (NativeMemoryProgram.ordered ..) (actual).source
    (NativeMemoryProgram.covers q P F delta epsilon zero _ on real) seed
  have upper := upper q P F delta epsilon zero _ x
  change x.record.1.key≤((NativeCopiedCalibration.upper (NativeGroupedSolve.prepared q P)).get q.source:ℝ) at upper
  rw [NativeCopiedCalibration.upper_source,NNReal.coe_zero] at upper
  have floor := lower q P F delta epsilon zero _ x
  change (NativeRoles.baselines G (NativeCopiedBoundary.label q) (NativeCopiedBoundary.metric q)).baseline
    (⟨q.source,.hard⟩ : NativeRoles.Address q.addresses.size).index.val≤_ at floor
  simp only [RoleBaselines.Model.baseline,NativeRoles.baselines,NativeRoles.Address.decode_index] at floor
  change ((NativeCopiedBoundary.label q q.source : ℝ≥0):ℝ)≤_ at floor
  have atSource := (NativeCopiedBoundary.potential q).source
  rw [atSource,NNReal.coe_zero] at floor
  exact ⟨x,(NativeCopiedReceipts.source_read compare actual).2 _ (x.sampled compare),le_antisymm upper floor⟩

end UndirectedSSSP.NativeGraftSource

import NativeFiberJobs
import NativeCopiedBoundary

/-! Read the actual clock pointers in each executed fiber job. A
physical forward pair or an affordable same-root pair pays a recorded
callback; a ready item's actual first consumer can deliver a scalar
under the same geometry. -/

noncomputable section
set_option maxHeartbeats 1000000
namespace UndirectedSSSP.NativeFiberPayments
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeCopiedRows (Copy Registered)
open NativeFiberJobs (Family point placement source)
open NativeCopiedAdmission (Seen Covers Paid jobs)
open NativeCopiedReceipts (compiled)
open NativeCopiedProxyTimes (Routing Selected charge)
open NativeRootForest (Job)
open NativeOldRegistration (localTest test)
open OrderedCuts (Location)
open ProxyCalendar.ObservedForest (barrier)

variable {n m r c : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
variable (q : mask.Quotient) (p : Parameters) (D : Family q.addresses.size c r) (ε : ℝ) (slot : Fin c)

local notation "L" => NativeFiberJobs.layout q p D ε slot

private theorem projection {trees : Nat → MarkTree.Tree ℝ} (i : Nat) (x y : Location trees)
    (hx : x.tree=i) (hy : y.tree=i) (fee : ℝ) :
    localTest fee (if h : x.tree=i then congrArg trees h ▸ x.site else MarkTree.root _)
      (if h : y.tree=i then congrArg trees h ▸ y.site else MarkTree.root _) = test fee x y := by
  obtain ⟨j,x⟩ := x
  obtain ⟨k,y⟩ := y
  change j=i at hx
  change k=i at hy
  subst j k
  simp [test]

theorem clock {job : Job (Copy q.addresses.size c) (Copy q.addresses.size c)} (member : job∈jobs L)
    (a b : Copy q.addresses.size c) (ha : (placement D).root a=job.id) (hb : (placement D).root b=job.id)
    (fee : ℝ) :
    localTest fee (job.location.address a) (job.location.address b) = test fee (point D a) (point D b) := by
  obtain ⟨calibrated,calIn,rfl⟩ := List.mem_map.mp member
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp calIn
  obtain ⟨i,_,built⟩ := List.mem_filterMap.mp j.property
  obtain ⟨sites,h,eq⟩ := (NativeFiberJobs.shape ..).mp built
  have root := congrArg (fun z => z.original.id) eq
  change localTest fee (j.val.original.location.address a) (j.val.original.location.address b) = _
  rw [eq]
  exact projection i.val _ _ (ha.trans root) (hb.trans root) fee

theorem ports {job : Job (Copy q.addresses.size c) (Copy q.addresses.size c)} (member : job∈jobs L) :
    job.location.ports = NativeCopiedRows.ports (NativeRoles.table (geometry q p)) (placement D)
      (source q slot) job.id D.bottom := by
  obtain ⟨calibrated,calIn,rfl⟩ := List.mem_map.mp member
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp calIn
  obtain ⟨i,_,built⟩ := List.mem_filterMap.mp j.property
  obtain ⟨sites,h,eq⟩ := (NativeFiberJobs.shape ..).mp built
  have original : j.val.original.location.ports = NativeCopiedRows.ports (NativeRoles.table (geometry q p))
      (placement D) (source q slot) j.val.original.id D.bottom := by rw [eq]; rfl
  exact congrArg (fun z : ClosedPhysicalRoot.Ports (Copy q.addresses.size c) (Copy q.addresses.size c) =>
    {z with destination := fun f => Copy.decode (source q slot) f.address}) original

private theorem roots {trees : Nat → MarkTree.Tree ℝ} (fee : ℝ) (x y : Location trees) (yes : test fee x y=true) :
    x.tree<y.tree ∨ x.tree=y.tree := by
  by_cases same : x.tree=y.tree
  · exact .inr same
  · exact .inl (by simpa only [test,dite_eq_right same,decide_eq_true_eq] using yes)

/-- Reads at a passive pointer also use this inequality. The target
need not have fired, nor need it have its own real callback. -/
theorem bound {a b : Copy q.addresses.size c} (x : Seen L a)
    (fee : ℝ) (nn : 0≤fee) (yes : test fee (point D a) (point D b)=true) :
    (placement D).root a<(placement D).root b ∨ ((placement D).root a=(placement D).root b ∧
      barrier x.sample.reading.address (x.root.job.location.address b)≤fee) := by
  rcases roots fee _ _ yes with first | same
  · exact .inl first
  refine .inr ⟨same,?_⟩
  have member := (NativeRootForest.entered (compiled L) (L).seeds (jobs L) (GraphForest.initial (L).source) x.root x.opened).1
  have ptr := (NativeFiberJobs.routing q p D ε slot).inverse _ member _ _ (x.logged.assigned.trans (congrArg some x.handle))
  rw [←ptr]
  apply (NativeOldRegistration.localTest_barrier nn _ _).mp
  exact (clock q p D ε slot member a b x.home.symm (same.symm.trans x.home.symm) fee).trans yes

private theorem assigned {q : mask.Quotient} {p : Parameters} {layout : NativeCopiedSolve.Layout q p c r}
    {a : Copy q.addresses.size c} (y : Seen layout a) (run : NativeRootForest.Executed _ _) (same : y.root=run) :
    run.job.location.handle (same ▸ y.sample : NativePhysicalCalendar.Sample _ _ run.job.tree).reading.address=some a := by
  cases same
  exact y.logged.assigned.trans (congrArg some y.handle)

/-- A strict margin at the true logical receiver baseline implies paid
chronology of these two actual observations, across all root numbers. -/
theorem paid {a b : Copy q.addresses.size c} (x : Seen L a) (y : Seen L b)
    (fee : ℝ) (nn : 0≤fee) (yes : test fee (point D a) (point D b)=true)
    (gap : x.record.1.key+fee < (NativeRoles.baselines (geometry q p) (NativeCopiedBoundary.label q)
      (NativeCopiedBoundary.metric q)).baseline b.role.index.val) : Paid x y := by
  rcases bound q p D ε slot x fee nn yes with earlier | ⟨root,localFee⟩
  · exact .forward earlier
  have same := x.shared (NativeFiberJobs.ordered q p D ε slot) y root
  have member := (NativeRootForest.entered (compiled L) (L).seeds (jobs L) (GraphForest.initial (L).source) x.root x.opened).1
  have route := NativeFiberJobs.routing q p D ε slot
  have receiver := route.inverse _ member _ _ (assigned y x.root same)
  apply NativeCopiedCalibration.paid (NativeFiberJobs.raw q p D ε slot) _ (NativeCopiedBoundary.label q)
    (NativeCopiedBoundary.metric q) x y same (route.nonnegative _ member) x.record.1.key le_rfl
  rw [←receiver]
  exact (add_le_add le_rfl localFee).trans_lt gap

/-- Actual once-only J delivery uses the root/LCA comparison discharged
above, including an earlier matching callback in the donor's root. -/
theorem ready {a : Copy q.addresses.size c} (x : Seen L a) (row : Registered (HardeningPipeline.edges q.numerical) c)
    (z : ℝ≥0) (selected : Selected L x row z) (cover : Covers L row.head) (limit fee : ℝ) (nn : 0≤fee)
    (yes : test fee (point D a) (point D row.head)=true) (distinct : a≠row.head)
    (margin : x.record.1.key+fee≤limit) (offer : charge q p row z≤limit) :
    ∃ y : Seen L row.head, y.record.1.key≤limit := by
  apply NativeCopiedProxyTimes.deliver L (NativeFiberJobs.ordered ..) (NativeFiberJobs.routing ..) x row z selected cover limit offer
  rcases bound q p D ε slot x fee nn yes with prior | ⟨same,obstacle⟩
  · exact .inl prior
  · exact .inr ⟨same,distinct,(add_le_add le_rfl obstacle).trans margin⟩

end UndirectedSSSP.NativeFiberPayments

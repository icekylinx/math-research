import NativeAssignedMountedActiveObserver
import NativeAssignedMountedShort
import NativeMemoryActiveShort

/-! A backwards-selected short active move uses the actual promoted
launch group. Its observer shares the receiving container or reaches it for free. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace UndirectedSSSP.NativeAssignedMountedActiveShort
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity roster)
open NativeOldRegistration (test base)
open NativeMemoryTargets (direction)
open NativeBodyMemory (radius)
open NativeLanePointers (origin)
open OrderedCuts (original)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (δ : ℝ) (seed : Fin (capacity q D)) (inside : D.fallback.tree<D.count)
  (dp : 0≤δ) (guard : 1≤p.guard) (η : ℝ)
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "ops" => NativeRoles.operations E T p.guard
local notation "μ" => NativeMemoryRegistration.micro q
local notation "μpos" => NativeMemoryRegistration.micro_positive q
local notation "first_" => NativeAssignedRegularExecution.family q p D δ seed inside dp guard (fun _=>0) (fun _=>0)
local notation "assigned" => NativeAssignedPromotedJobs.program q p D δ seed inside dp guard η (μ) (μpos)
local notation "before" => NativeAssignedPromotedJobs.start q p D δ seed inside dp guard
local notation "frame" => NativeAssignedPromotedJobs.frames q p D δ seed inside dp guard η (μ)
local notation "point" => NativeAssignedPromotedJobs.clock q p D δ seed inside dp guard η (μ)
local notation "ptr" => NativeAssignedMountedMotion.pointer q p D δ seed inside dp guard η
local notation "scope_" => NativeAssignedMountedScopes.scope q p D δ seed inside dp guard η
local notation "wish" => NativeAssignedPromotedJobs.targets q p D δ seed inside dp guard η

open NativeMemoryOperating (currentRow)
open NativeCopiedReadyRows (proxy Scope)
open NativeMemoryCopies (read old)
open NativeMemoryTargets (budget)
open NativeBodyMemory (native)
open MemoryBands (Band advance)

theorem actual (gap : 12*δ≤η) (r : currentRow q D) (a : Handle q D)
    (stored : r∈NativeCopiedRows.register ops (assigned).placement (assigned).permits)
    (fromReceipt : r.tail.role.role=.receipt) (toSentinel : r.head.role.role=.sentinel)
    (slots : old r.launchSlot=old r.fromSlot) (j : Fin (G).bodyCount)
    (oa : (G).owner.get a.site=some j) (ox : (G).owner.get r.tail.site=some j) (oy : (G).owner.get r.head.site=some j)
    (listed : a∈roster q p D) (launcher : proxy r∈roster q p D)
    (here : Scope T (assigned).placement a r)
    (past next : Band ℝ) (own : native M r.tail.site=some next)
    (endBand : read M r.head=some (some past)) (launchBand : read M (proxy r)=some (some (advance past next false)))
    (short : (((E).get r.op.id).weight:ℝ)≤4*max (radius G r.tail.site) (radius G r.head.site))
    (unbroken : next.index<past.index → next.index+1≥past.index ∧ past.segment=next.segment) :
    (((point) a).tree=((point) r.head).tree ∧ (scope_) a=(scope_) r.head) ∨
      test 0 ((point) a) ((point) r.head)=true := by
  have ep : 0≤η := by linarith
  obtain ⟨id,_,on,_,_⟩ := (NativeCopiedRows.register_exact ..).mp stored
  have head := (NativeMemoryJobs.roster_exact q p D r.head).mpr
    ⟨(NativeRoles.operations_roles T p.guard (List.fst_mem_of_mem_zipIdx id)).2.1,on⟩
  have baseEq : NativeOldRegistration.base (proxy r).role=NativeOldRegistration.base r.tail.role := by
    unfold NativeOldRegistration.base
    change (⟨r.tail.site,.sentinel⟩ : NativeRoles.Address q.addresses.size)=⟨r.tail.site,_⟩
    rw [fromReceipt]
  have original := NativeAssignedMountedTerminals.old_base q p D δ seed inside dp guard (proxy r) r.tail baseEq slots
  have cost := NativeAssignedMountedRows.first q p D δ seed inside dp guard η r stored
  rw [←original,NativeMemoryShort.work q p D r δ j ox oy] at cost
  have nn : 0≤δ*((((E).get r.op.id).weight:ℝ)+radius G r.tail.site+radius G r.head.site) :=
    mul_nonneg dp (add_nonneg (add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (NNReal.coe_nonneg _))
  rw [max_comm] at short
  have bill := NativeMemoryOrder.short_nondecrease_paid G (NativeMemoryRegistration.soft q p) oy ox
    (NativeMemoryShort.receipt q p D _ _ endBand) own unbroken short dp gap
    (le_refl (δ*((((E).get r.op.id).weight:ℝ)+radius G r.head.site+radius G r.tail.site)))
  have atX := NativeMemoryShort.amount q p D _ η _ launchBand (by change NativeRoles.Role.sentinel≠.late; decide)
  have atY := NativeMemoryShort.amount q p D _ η _ endBand (by rw [toSentinel]; decide)
  have first : direction a.role.role=some true := by rw [here.first]; rfl
  have last : direction r.head.role.role=some true := by rw [toSentinel]; rfl
  have mono : budget M η r.head≤budget M η (proxy r) := by rw [atX,atY]; exact mul_le_mul_of_nonneg_left bill.1 ep
  have pay : test (budget M η (proxy r)) ((before) (proxy r)) ((before) r.head)=true := by
    rw [atX]
    apply NativeMemoryShort.monotone nn _ _ _ cost
    simpa only [add_right_comm] using bill.2
  have ownA : ((T).get a.site).body=some j := by simpa only [NativeRoles.table_read] using oa
  have ownX : ((T).get (proxy r).site).body=some j := by
    change ((T).get r.tail.site).body=some j
    simpa only [NativeRoles.table_read] using ox
  have ownY : ((T).get r.head.site).body=some j := by simpa only [NativeRoles.table_read] using oy
  have choices := NativeAssignedMountedScopes.pass q p D δ seed inside dp guard η ep j (proxy r) r.head launcher head ownX ownY true rfl last mono pay
  have home : ((point) a).tree=((point) (proxy r)).tree := here.root
  have sharing : (scope_) a=(scope_) (proxy r) := here.container
  rcases choices with ⟨same,container⟩ | free
  · exact .inl ⟨home.trans same,sharing.trans container⟩
  · by_cases apart : (scope_) (proxy r)=(scope_) r.head
    · by_cases same : ((before) (proxy r)).tree=((before) r.head).tree
      · exact .inl ⟨home.trans same,sharing.trans apart⟩
      · right
        have diff : ((point) (proxy r)).tree≠((point) r.head).tree := same
        have earlier : ((point) (proxy r)).tree<((point) r.head).tree := by
          simpa only [test,dite_eq_right diff,decide_eq_true_eq] using free
        have forward := home.trans_lt earlier
        simp only [test,dite_eq_right forward.ne,decide_eq_true_eq]
        exact forward
    · exact .inr (NativeAssignedMountedActiveObserver.actual q p D δ seed inside dp guard η a (proxy r) r.head listed launcher head j
        ownA ownX ownY first rfl last home sharing apart free)


end UndirectedSSSP.NativeAssignedMountedActiveShort

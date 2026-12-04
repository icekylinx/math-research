import NativeMemoryActiveObserver
import NativeMemoryShort
import NativeCopiedReadyRows

/-! On a short backward-memory step the .ready row reads a passive receipt
and launches from a separately chosen J lane. Every actual observer in that
launch group either already covers the recipient group or moves there for free. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryActiveShort
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle capacity roster scope)
open NativeMemoryOperating (currentRow)
open NativeMemoryRegistration (raw micro)
open NativeCopiedReadyRows (proxy Scope)
open NativeMemoryCopies (read old)
open NativeMemoryTargets (budget direction)
open NativeBodyMemory (native radius)
open MemoryBands (Band advance)
open NativeOldRegistration (test)
open OrderedCuts (Hierarchy)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G
local notation "E" => HardeningPipeline.edges q.numerical
local notation "ops" => NativeRoles.operations E T p.guard
local notation "clock" => NativeMemoryJobs.clock q p D
local notation "initial" => NativeMemoryJobs.start q p D

theorem actual (δ ε : ℝ) (dp : 0≤δ) (gap : 12*δ≤ε) (guard : 1≤p.guard) (shape : ∀i,Hierarchy (D.trees i))
    (source : Fin (capacity q D)) (r : currentRow q D) (a : Handle q D)
    (stored : r∈NativeCopiedRows.register ops (raw q p D δ ε source).placement (raw q p D δ ε source).permits)
    (fromReceipt : r.tail.role.role=.receipt) (toSentinel : r.head.role.role=.sentinel)
    (slots : old r.launchSlot=old r.fromSlot) (j : Fin (G).bodyCount)
    (oa : (G).owner.get a.site=some j) (ox : (G).owner.get r.tail.site=some j) (oy : (G).owner.get r.head.site=some j)
    (listed : a∈roster q p D) (launcher : proxy r∈roster q p D)
    (here : Scope T (raw q p D δ ε source).placement a r)
    (past next : Band ℝ) (own : native M r.tail.site=some next)
    (endBand : read M r.head=some (some past)) (launchBand : read M (proxy r)=some (some (advance past next false)))
    (short : (((E).get r.op.id).weight:ℝ)≤4*max (radius G r.tail.site) (radius G r.head.site))
    (unbroken : next.index<past.index → next.index+1≥past.index ∧ past.segment=next.segment) :
    ((clock δ ε (micro q) a).tree=(clock δ ε (micro q) r.head).tree ∧ scope q p D δ ε a=scope q p D δ ε r.head) ∨
      test 0 (clock δ ε (micro q) a) (clock δ ε (micro q) r.head)=true := by
  have ep : 0≤ε := by linarith
  obtain ⟨id,_,on,_,_⟩ := (NativeCopiedRows.register_exact ..).mp stored
  have head := (NativeMemoryJobs.roster_exact q p D r.head).mpr
    ⟨(NativeRoles.operations_roles T p.guard (List.fst_mem_of_mem_zipIdx id)).2.1,on⟩
  have baseEq : NativeOldRegistration.base (proxy r).role=NativeOldRegistration.base r.tail.role := by
    unfold NativeOldRegistration.base
    change (⟨r.tail.site,.sentinel⟩ : NativeRoles.Address q.addresses.size)=⟨r.tail.site,_⟩
    rw [fromReceipt]
  have original := NativeMemoryTerminalBanks.old_base q p D δ (proxy r) r.tail baseEq slots
  have cost := NativeMemoryOperating.first q p D δ ε dp guard shape source r stored
  rw [←original,NativeMemoryShort.work q p D r δ j ox oy] at cost
  have nn : 0≤δ*((((E).get r.op.id).weight:ℝ)+radius G r.tail.site+radius G r.head.site) :=
    mul_nonneg dp (add_nonneg (add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (NNReal.coe_nonneg _))
  rw [max_comm] at short
  have bill := NativeMemoryOrder.short_nondecrease_paid G (NativeMemoryRegistration.soft q p) oy ox
    (NativeMemoryShort.receipt q p D _ _ endBand) own unbroken short dp gap
    (le_refl (δ*((((E).get r.op.id).weight:ℝ)+radius G r.head.site+radius G r.tail.site)))
  have atX := NativeMemoryShort.amount q p D _ ε _ launchBand (by change NativeRoles.Role.sentinel≠.late; decide)
  have atY := NativeMemoryShort.amount q p D _ ε _ endBand (by rw [toSentinel]; decide)
  have first : direction a.role.role=some true := by rw [here.first]; rfl
  have last : direction r.head.role.role=some true := by rw [toSentinel]; rfl
  have mono : budget M ε r.head≤budget M ε (proxy r) := by rw [atX,atY]; exact mul_le_mul_of_nonneg_left bill.1 ep
  have pay : test (budget M ε (proxy r)) (initial δ (proxy r)) (initial δ r.head)=true := by
    rw [atX]
    apply NativeMemoryShort.monotone nn _ _ _ cost
    simpa only [add_right_comm] using bill.2
  have ownA : ((T).get a.site).body=some j := by simpa only [NativeRoles.table_read] using oa
  have ownX : ((T).get (proxy r).site).body=some j := by
    change ((T).get r.tail.site).body=some j
    simpa only [NativeRoles.table_read] using ox
  have ownY : ((T).get r.head.site).body=some j := by simpa only [NativeRoles.table_read] using oy
  have choices := NativeMemoryContainers.pass q p D δ ε ep j (proxy r) r.head launcher head ownX ownY true rfl last mono pay
  have home : (clock δ ε (micro q) a).tree=(clock δ ε (micro q) (proxy r)).tree := here.root
  have sharing : scope q p D δ ε a=scope q p D δ ε (proxy r) := here.container
  rcases choices with ⟨same,container⟩ | free
  · exact .inl ⟨home.trans same,sharing.trans container⟩
  · by_cases apart : scope q p D δ ε (proxy r)=scope q p D δ ε r.head
    · by_cases same : (initial δ (proxy r)).tree=(initial δ r.head).tree
      · exact .inl ⟨home.trans same,sharing.trans apart⟩
      · right
        have diff : (clock δ ε (micro q) (proxy r)).tree≠(clock δ ε (micro q) r.head).tree := same
        have earlier : (clock δ ε (micro q) (proxy r)).tree<(clock δ ε (micro q) r.head).tree := by
          simpa only [test,dite_eq_right diff,decide_eq_true_eq] using free
        have forward := home.trans_lt earlier
        simp only [test,dite_eq_right forward.ne,decide_eq_true_eq]
        exact forward
    · exact .inr (NativeMemoryActiveObserver.actual q p D δ ε a (proxy r) r.head listed launcher head j
        ownA ownX ownY first rfl last home sharing apart free)

end UndirectedSSSP.NativeMemoryActiveShort

import NativeOwnerCoherence

/-! A positive physical donor release can pay the logarithmic master restoration
at the population of its whole owner. Its own entropy charge and the restoration
are bounded by the increment of the *same* per-body ledger. A sequence allocates
its fresh occurrence names itself and charges its actual released handles. -/

namespace UndirectedSSSP.NativeDonorCharges

open HandledHeap (Queue Site liveSet)
open HeapOfferReadiness (Invariant)
open HeapDegreeHistory (Certified)
open HeapThresholdReport (Downward)
open HeapDeleteCost (workPotential)
open NativeOwnerLedger (Route Hook Stop Interval deliver members unit ledger)
open NativeCohortGrowth (hist fee)
open NativeOwnerCoherence (Coherent)

variable {n : Nat} {W : Type*} [LinearOrder W]

structure Batch (n : Nat) (W : Type*) where
  donor : Queue n W
  count : Nat
  marks : Vector Bool n
  admit : W → Bool
  stream : List (Site n × W)
  parent : Nat
  region : Interval
  ready : Site n → Bool
  masterCount : Nat

def Batch.result (b : Batch n W) := HeapDonorOccurrence.run b.count b.donor b.admit b.marks b.stream

def Batch.issue (b : Batch n W) (serial : Nat) : Hook n :=
  NativeOwnerLedger.fromDonor b.result b.parent serial b.region b.ready

/-- The upper bound conservatively allows a restore at every positive transfer,
even when the donor empties and its static group stays detached. -/
def Batch.restore (b : Batch n W) : Nat :=
  if b.result.released.isEmpty then 0 else b.masterCount.log2+1

structure Fits (b : Batch n W) (s : Vector Route n) (pool : Finset (Site n)) : Prop where
  valid : Invariant b.donor
  cert : Certified b.donor.forest
  count : (liveSet b.donor.forest).card=b.count
  free : ∀ x, b.marks.get x=false
  downward : Downward b.admit
  owned : ∀ x∈liveSet b.donor.forest, x∈pool ∧ (s.get x).ready=false ∧ (s.get x).owner=b.parent
  /-- A master's capacity may be the population cached when its owner was
  created. Even after some tickets leave, this historical cohort stays fixed. -/
  groups : ∀ x∈liveSet b.donor.forest, b.masterCount ≤ (members pool (hist s) (hist s x)).card

private theorem log_mono {a b : Nat} (le : a ≤ b) : a.log2 ≤ b.log2 := by
  rcases Nat.eq_zero_or_pos a with rfl | pos
  · simp
  · exact (Nat.le_log2 (pos.trans_le le).ne').mpr ((Nat.log2_self_le pos.ne').trans le)

/-- One nonempty actual destination has enough entropy allowance to pay a
logarithmic rebuild at the source population, including the full-population case. -/
theorem one_restore (P k : Nat) (positive : 0<k) :
    P.log2+1 ≤ k*(P.log2-k.log2+4) := by
  have big := Nat.le_mul_of_pos_left (P.log2-k.log2) positive
  have small := Nat.log2_le_self k
  rw [Nat.mul_add]
  omega

private theorem unchanged (b : Batch n W) (serial : Nat) : (b.issue serial).handles=b.result.released := rfl

theorem batch_paid {b : Batch n W} {s : Vector Route n} {pool : Finset (Site n)} {serial : Nat}
    (valid : Fits b s pool) (coherent : Coherent s pool serial) :
    let h := b.issue serial
    let next := deliver s h
    h.handles.Nodup ∧ Coherent next pool (serial+1) ∧
    b.result.work + 2*workPotential b.result.final.donor.forest + 771*b.restore + 1294*ledger pool (hist s) ≤
      2*workPotential b.donor.forest + 1 + 57*b.stream.length + 1294*ledger pool (hist next) := by
  let h := b.issue serial
  let next := deliver s h
  obtain ⟨unique,sub,_,_,_,_,_⟩ := HeapDonorOccurrence.run_account valid.valid valid.cert valid.downward b.count
    valid.count.le b.marks valid.free b.stream
  have distinct : h.handles.Nodup := unique
  refine ⟨distinct,NativeOwnerCoherence.advance h distinct coherent,?_⟩
  obtain ⟨path,whereAt⟩ := coherent.paths
  let source := path b.parent
  have own : NativeDonorLedger.Owns s pool b.donor b.parent source := by
    intro x present
    obtain ⟨inside,active,resident⟩ := valid.owned x present
    exact ⟨inside,active,resident,by simpa [hist,source,resident] using (whereAt x inside active).2⟩
  let left := Stop.child serial :: source
  let right := Stop.ready serial :: source
  let L := fee pool next left
  let R := fee pool next right
  let S := (members pool (hist next) source).card
  have owners (x : Site n) (member : x∈h.handles) := own x (sub (List.mem_toFinset.mpr member))
  have Lpop := NativeDonorLedger.exact_groups distinct coherent.fresh owners (.child serial) (show _=h.child from rfl)
  have Rpop := NativeDonorLedger.exact_groups distinct coherent.fresh owners (.ready serial) (show _=h.child from rfl)
  have payRestore : b.restore ≤ L+R := by
    by_cases empty : b.result.released.isEmpty=true
    · simp [Batch.restore,empty]
    · have count := NativeDonorLedger.group_card h s distinct
      rw [show h.child=serial from rfl,←Lpop,←Rpop] at count
      change b.result.released.length = (members pool (hist next) left).card+(members pool (hist next) right).card at count
      have positive : 0<b.result.released.length := by cases row : b.result.released <;> simp [row] at empty ⊢
      have one : 0 < (members pool (hist next) left).card ∨ 0 < (members pool (hist next) right).card := by omega
      obtain ⟨x,inBatch⟩ : ∃ x, x ∈ b.result.released := (List.length_pos_iff_exists_mem).mp positive
      have on := sub (List.mem_toFinset.mpr inBatch)
      have old := valid.groups x on
      have atOwner := (own x on).2.2.2
      change hist s x=source at atOwner
      rw [atOwner] at old
      have older : NativeCohortGrowth.older source serial := by
        intro tag seen
        have reg : tag ∈ hist s x := by rwa [atOwner]
        exact coherent.fresh x (own x on).1 tag reg
      have frozen := NativeCohortGrowth.frozen h distinct s pool source older
      have allowed : b.masterCount≤S := by simpa [S,next,frozen] using old
      have small := log_mono allowed
      rw [Batch.restore,ite_eq_right empty]
      rcases one with hit | hit
      · have paid : S.log2+1≤L := one_restore S _ hit
        omega
      · have paid : S.log2+1≤R := one_restore S _ hit
        omega
  have physical := NativeDonorLedger.charge valid.valid valid.cert valid.downward b.count valid.count
    b.marks valid.free b.stream s pool b.parent serial b.region b.ready source own coherent.fresh
  change b.result.work + 2*workPotential b.result.final.donor.forest ≤ 2*workPotential b.donor.forest +
    1 + 57*b.stream.length + 523*(L+R) at physical
  have expands := NativeCohortGrowth.growth h distinct s pool coherent.fresh source
  change ledger pool (hist s)+L+R ≤ ledger pool (hist next) at expands
  change b.result.work+2*workPotential b.result.final.donor.forest+771*b.restore+1294*ledger pool (hist s) ≤
    2*workPotential b.donor.forest+1+57*b.stream.length+1294*ledger pool (hist next)
  omega

structure Totals (n : Nat) where
  routes : Vector Route n
  hooks : List (Hook n)
  work : Nat
  writes : Nat
  restore : Nat
  before : Nat
  after : Nat

def run (s : Vector Route n) (serial : Nat) : List (Batch n W) → Totals n
  | [] => ⟨s,[],0,0,0,0,0⟩
  | b::bs =>
    let h := b.issue serial
    let tail := run (deliver s h) (serial+1) bs
    ⟨tail.routes,h::tail.hooks,b.result.work+tail.work,b.stream.length+tail.writes,b.restore+tail.restore,
      2*workPotential b.donor.forest+tail.before,2*workPotential b.result.final.donor.forest+tail.after⟩

def Legal (s : Vector Route n) (serial : Nat) (pool : Finset (Site n)) : List (Batch n W) → Prop
  | [] => True
  | b::bs => Fits b s pool ∧ Legal (deliver s (b.issue serial)) (serial+1) pool bs

theorem run_paid {s : Vector Route n} {pool : Finset (Site n)} {serial : Nat}
    (coherent : Coherent s pool serial) (bs : List (Batch n W)) (valid : Legal s serial pool bs) :
    let r := run s serial bs
    r.routes=NativeOwnerLedger.execute s r.hooks ∧
    r.work+r.after+771*r.restore+1294*ledger pool (hist s) ≤
      r.before+bs.length+57*r.writes+1294*ledger pool (hist r.routes) := by
  induction bs generalizing s serial with
  | nil => simp [run,NativeOwnerLedger.execute]
  | cons b bs ih =>
    obtain ⟨_,grown,paid⟩ := batch_paid valid.1 coherent
    obtain ⟨routed,rest⟩ := ih grown valid.2
    refine ⟨routed,?_⟩
    simp only [run,List.length_cons,Nat.mul_add]
    omega

/-- The measured sum of donor work and positive restoration allowances on one
body is bounded globally. The logs and all source words come from 'run' itself. -/
theorem body_paid {g : MarkTree.Tree ℝ} (idx : NativeCutPatches.Index g) (addresses : Site n → MarkTree.Site g)
    (root lo : Nat) (pool : Finset (Site n)) (batches : List (Batch n W))
    (valid : Legal (NativeOwnerLedger.seed idx addresses root lo) (root+1) pool batches) :
    let r := run (NativeOwnerLedger.seed idx addresses root lo) (root+1) batches
    r.work + r.after + 771*r.restore ≤ r.before + batches.length + 57*r.writes +
      1294*(pool.card*(pool.card.log2 + 4*((NativePassiveDeltas.leaves g).log2+1))) := by
  have ⟨final,paid⟩ := run_paid (NativeOwnerCoherence.initial idx addresses root lo pool) batches valid
  have bound := NativeOwnerLedger.routed_budget idx addresses root lo
    (run (NativeOwnerLedger.seed idx addresses root lo) (root+1) batches).hooks pool
  rw [←final] at bound
  unfold hist at paid
  omega

end UndirectedSSSP.NativeDonorCharges

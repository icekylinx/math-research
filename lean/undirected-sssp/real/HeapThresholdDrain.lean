import HeapBatchErase

/-! The complete local heap operations of Section 9. Report and specified-handle deletion
share a single amortized bound, including the initial root traversal of a positive query.
A vacant query reads its minimum once and leaves the physical heap intact. -/

namespace UndirectedSSSP.HeapThresholdDrain

open HandledHeap
open HeapOfferReadiness (Invariant)
open HeapDegreeHistory (Certified bucketCapacity)
open HeapThresholdReport (report Downward)
open HeapBatchErase (erase)
open HeapDeleteCost (workPotential)

variable {n : Nat} {W : Type*} [LinearOrder W]

/-- An integer upper model of the output-sensitive batch charge. -/
def price (P k : Nat) : Nat := ((P/k).log2+1)*k

private theorem log_mono {a b : Nat} (bound : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases zero : a=0
  · simp [zero]
  · exact (Nat.le_log2 ((Nat.pos_of_ne_zero zero).trans_le bound).ne').mpr ((Nat.log2_self_le zero).trans bound)

theorem capacity_le_price {P k : Nat} (positive : 0 < k) (fits : k ≤ P) :
    bucketCapacity P ≤ 9*price P k := by
  let q := P/k
  have block : P < (q+1)*k := (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self _)
  have kblock : k < 2^(k.log2+1) := Nat.lt_log2_self
  have qblock : q < 2^(q.log2+1) := Nat.lt_log2_self
  have cap : P < 2^((q.log2+1)+(k.log2+1)) := by
    rw [Nat.pow_add]
    exact block.trans_le (Nat.mul_le_mul qblock kblock.le)
  have logarithm := (Nat.log2_lt (positive.trans_le fits).ne').mpr cap
  have smaller := Nat.log2_le_self k
  have qpart := Nat.le_mul_of_pos_right (q.log2+1) positive
  have kpart : k ≤ (q.log2+1)*k := Nat.le_mul_of_pos_left k (Nat.succ_pos q.log2)
  change 3*(P.log2+1) ≤ 9*((q.log2+1)*k)
  omega

private theorem degree_price (P k : Nat) : (3*(P/k).log2+9)*k ≤ 9*price P k := by
  unfold price
  simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_add]
  omega

/-- The only fixed-size charge of the final consolidation is absorbed even when the
batch is a singleton. The input may use a known upper bound on occupied slots. -/
theorem specified_cost {q : Queue n W} (valid : Invariant q) (cert : Certified q.forest)
    (targets : List (Site n)) (distinct : targets.Nodup) (live : ∀ x ∈ targets, q.forest.live.get x = true)
    (P : Nat) (bound : (liveSet q.forest).card ≤ P) :
    let done := erase (bucketCapacity P) q targets
    done.work + workPotential done.queue.forest ≤ workPotential q.forest + 257*price P targets.length := by
  cases targets with
  | nil => simp [erase,price]
  | cons x xs =>
    let targets := x::xs
    have positive : 0 < targets.length := Nat.succ_pos _
    have inSet : targets.toFinset ⊆ liveSet q.forest := fun y member =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,live y (List.mem_toFinset.mp member)⟩
    have fits := (Finset.card_le_card inSet).trans bound
    rw [List.toFinset_card_of_nodup distinct] at fits
    have cap := capacity_le_price positive fits
    have degree := degree_price P targets.length
    have flat : targets.length ≤ price P targets.length := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have charged := (HeapBatchErase.specified valid cert targets distinct live P bound).2.2.2
    change (erase (bucketCapacity P) q targets).work + workPotential (erase (bucketCapacity P) q targets).queue.forest ≤
      workPotential q.forest + 257*price P targets.length
    omega

structure Result (n : Nat) (W : Type*) where
  handles : List (Site n)
  queue : Queue n W
  work : Nat

def drain (P : Nat) (q : Queue n W) (admit : W → Bool) : Result n W :=
  let hits := report q admit
  let done := erase (bucketCapacity P) q hits.handles
  ⟨hits.handles, done.queue, hits.tests + done.work⟩

/-- The returned queue can serve the next online update immediately. Each qualifying
handle is removed once and every retained handle keeps its original key. -/
theorem exact {q : Queue n W} (valid : Invariant q) (cert : Certified q.forest)
    {admit : W → Bool} (down : Downward admit) (P : Nat) (bound : (liveSet q.forest).card ≤ P) :
    let done := drain P q admit
    Invariant done.queue ∧ Certified done.queue.forest ∧ done.handles.Nodup ∧
    (∀ x, x ∈ done.handles ↔ ∃ w, q.key.get x = some w ∧ admit w = true) ∧
    (∀ x, done.queue.key.get x = (q.key.get x).filter (fun w => !(admit w))) := by
  obtain ⟨hits,distinct⟩ := HeapThresholdReport.exact_handles valid down
  have live (x : Site n) (seen : x ∈ (report q admit).handles) : q.forest.live.get x = true := by
    obtain ⟨w,key,_⟩ := (hits x).mp seen
    exact (valid.keyLive x).mpr ⟨w,key⟩
  obtain ⟨newValid,history,keys,_⟩ := HeapBatchErase.specified valid cert _ distinct live P bound
  refine ⟨newValid,history,distinct,hits,?_⟩
  intro x
  change (erase _ q (report q admit).handles).queue.key.get x = _
  rw [keys]
  by_cases seen : x ∈ (report q admit).handles
  · obtain ⟨w,value,ok⟩ := (hits x).mp seen
    simp [seen,value,ok,Option.filter]
  · cases value : q.key.get x with
    | none => simp [seen]
    | some w =>
      have no : admit w ≠ true := fun ok => seen ((hits x).mpr ⟨w,value,ok⟩)
      cases eq : admit w <;> simp_all [Option.filter]

/-- The failed query follows its cached-pointer branch and performs no heap update. -/
theorem failed {q : Queue n W} (valid : Invariant q) {admit : W → Bool} (down : Downward admit) (P : Nat)
    (empty : (drain P q admit).handles = []) : (drain P q admit).queue = q ∧ (drain P q admit).work = 1 := by
  change (report q admit).handles = [] at empty
  simp [drain,empty,erase,HeapThresholdReport.failed valid down empty]

/-- This charge includes the unsuccessful-minimum test and the original root row
inspected on success. All branching uses online heap reads. -/
theorem amortized {q : Queue n W} (valid : Invariant q) (cert : Certified q.forest)
    {admit : W → Bool} (down : Downward admit) (P : Nat) (bound : (liveSet q.forest).card ≤ P) :
    let result := drain P q admit
    result.work + 2*workPotential result.queue.forest ≤
      2*workPotential q.forest + 1 + 523*price P result.handles.length := by
  let targets := (report q admit).handles
  by_cases empty : targets = []
  · obtain ⟨same,one⟩ := failed valid down P empty
    change (drain P q admit).work + 2*workPotential (drain P q admit).queue.forest ≤ _ + _ + 523*price P targets.length
    simp [same,one,empty,price,Nat.add_comm]
  · have positive : 0 < targets.length := List.length_pos_iff.mpr empty
    obtain ⟨hits,unique⟩ := HeapThresholdReport.exact_handles valid down
    have live (x : Site n) (seen : x ∈ targets) : q.forest.live.get x = true := by
      obtain ⟨w,key,_⟩ := (hits x).mp seen
      exact (valid.keyLive x).mpr ⟨w,key⟩
    let done := erase (bucketCapacity P) q targets
    have cost := specified_cost valid cert targets unique live P bound
    have roots := HeapBatchErase.roots_paid valid cert targets unique live positive (bucketCapacity P)
    have checks := HeapThresholdReport.batch_work valid cert down positive
    have mon := log_mono (Nat.div_le_div_right (c := targets.length) bound)
    have larger := Nat.mul_le_mul_right targets.length (Nat.add_le_add_right (Nat.mul_le_mul_left 3 mon) 9)
    have branches := larger.trans (degree_price P targets.length)
    change done.work + workPotential done.queue.forest ≤ workPotential q.forest + 257*price P targets.length at cost
    change (HeapThresholdReport.roots q).length ≤ done.work at roots
    change (report q admit).tests ≤ 1 + _ + (3*((liveSet q.forest).card/targets.length).log2+9)*targets.length at checks
    change (report q admit).tests + done.work + 2*workPotential done.queue.forest ≤
      2*workPotential q.forest + 1 + 523*price P targets.length
    omega

theorem open_cut (t : W) : Downward (fun v => decide (v<t)) := by
  intro a b small below
  exact decide_eq_true (small.trans_lt (of_decide_eq_true below))

theorem closed_cut (t : W) : Downward (fun v => decide (v≤t)) := by
  intro a b small below
  exact decide_eq_true (small.trans (of_decide_eq_true below))

end UndirectedSSSP.HeapThresholdDrain

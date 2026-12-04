import HeapDeleteCost
import HeapThresholdReport

/-! Specified-handle batch deletion on the actual linking heap. Each handle is cut to
a root with ordinary loss repair. All but the last are erased without consolidation.
The last promotes its children and consolidates the entire surviving forest once. -/

namespace UndirectedSSSP.HeapBatchErase

open HandledHeap
open HeapReadiness (Rows)
open HeapOfferReadiness (Invariant)
open HeapDegreeHistory (Certified bucketCapacity)
open HeapDeleteMin (Ready finish remainingKeys afterPromotion)
open HeapDeleteCost (actualDeleteWork workPotential)
open HeapConsolidation (Root)

variable {n : Nat} {W : Type*} [LinearOrder W]

/-- All heap guarantees except the cached minimum, which is unobserved inside a batch. -/
private structure Stable (q : Queue n W) : Prop where
  cert : Certified q.forest
  parents : Parents q.forest
  ordered : HeapOrdered q
  keyLive : ∀ v, q.forest.live.get v = true ↔ ∃ w, q.key.get v = some w

private def ParentSubset (before after : Forest n) : Prop :=
  ∀ x p, after.parent.get x = some p → before.parent.get x = some p

private theorem degree_le {before after : Forest n} (rb : Rows before) (ra : Rows after)
    (parents : ParentSubset before after) (live : ∀ x, after.live.get x = true → before.live.get x = true)
    (x : Site n) : (readChildren after x).length ≤ (readChildren before x).length := by
  rw [ra.read_children, rb.read_children, ← List.toFinset_card_of_nodup (ra.unique _),
    ← List.toFinset_card_of_nodup (rb.unique _)]
  apply Finset.card_le_card
  intro y atChild
  obtain ⟨active, edge⟩ := (ra.owns _ y).mp (List.mem_toFinset.mp atChild)
  exact List.mem_toFinset.mpr ((rb.owns _ y).mpr ⟨live y active, parents y x edge⟩)

/-- Expose the specified handle alone. This operation never inspects a key or a root row. -/
def expose (h : Forest n) (x : Site n) : Cascade n :=
  match h.parent.get x with
  | none => ⟨h, 0, true⟩
  | some p => cutCascade h x p

def raised (q : Queue n W) (x : Site n) : Queue n W := { q with forest := (expose q.forest x).forest }

private theorem cascade_live (h : Forest n) (x : Site n) (fuel : Nat) :
    (cascade h x fuel).forest.live = h.live := by
  induction fuel generalizing h x with
  | zero => rfl
  | succ fuel ih =>
    cases edge : h.parent.get x with
    | none => simp [cascade,edge]
    | some p =>
      cases mark : h.marked.get x with
      | false => simp [cascade,edge,mark,setMark]
      | true =>
        have same : (cut h x p).live = h.live := rfl
        simpa only [cascade,edge,mark,↓reduceIte] using (ih (cut h x p) p).trans same

omit [LinearOrder W] in
private theorem expose_live (q : Queue n W) (x : Site n) : (raised q x).forest.live = q.forest.live := by
  cases edge : q.forest.parent.get x with
  | none => simp [raised,expose,edge]
  | some p =>
    change (expose q.forest x).forest.live = _
    have same : (cut q.forest x p).live = q.forest.live := rfl
    simpa only [expose,edge,cutCascade] using (cascade_live (cut q.forest x p) p n).trans same

omit [LinearOrder W] in
private theorem expose_subset (q : Queue n W) (x : Site n) : ParentSubset q.forest (raised q x).forest := by
  intro y b owner
  cases edge : q.forest.parent.get x with
  | none => simpa [raised,expose,edge] using owner
  | some p =>
    have prior := cascade_parent_subset (cut q.forest x p) p n y b
      (by simpa only [raised,expose,edge,cutCascade] using owner)
    by_cases eq : y = x <;> simp_all

private theorem expose_spec {q : Queue n W} (valid : Stable q) (x : Site n) (live : q.forest.live.get x = true) :
    Stable (raised q x) ∧ Root (raised q x).forest x ∧
      (expose q.forest x).cuts + potential (raised q x).forest ≤ potential q.forest + 4 := by
  cases edge : q.forest.parent.get x with
  | none => simpa [raised,expose,edge,Root,live] using valid
  | some p =>
    have good : Certified (raised q x).forest := by
      obtain ⟨r,⟨old⟩⟩ := valid.cert
      have same : (raised q x).forest = (cutCascade q.forest x p).forest := by simp [raised,expose,edge]
      rw [same]
      exact HeapDegreeHistory.cutCascade_history old x p valid.parents live edge
    have ranked : Parents (raised q x).forest := by
      simpa [raised,expose,edge,cutCascade] using
        cascade_parents (cut q.forest x p) p n (cut_parents valid.parents x p)
    refine ⟨⟨good,ranked,fun a b u v link => valid.ordered a b u v (expose_subset q x a b link), ?_⟩,
      ⟨by rw [expose_live]; exact live, ?_⟩, ?_⟩
    · intro v
      rw [expose_live]
      exact valid.keyLive v
    · simpa only [raised,expose,edge] using cutCascade_root q.forest x p
    · simpa only [raised,expose,edge] using cutCascade_credit q.forest x p valid.parents live edge

/-- The number of splice, row and consolidation operations taken by this execution. -/
structure Result (n : Nat) (W : Type*) where
  queue : Queue n W
  work : Nat

/-- Erase a handle while leaving all surviving roots unconsolidated.
Each physical child-row occurrence is read and promoted once. -/
def discard (q : Queue n W) (x : Site n) : Result n W :=
  let r := raised q x
  let children := readChildren r.forest x
  let f := HeapDeleteMin.promote (HeapDeleteMin.removeRoot r.forest x) x children
  ⟨⟨f,remainingKeys r x,none⟩, 2 + (expose q.forest x).cuts + 2*children.length⟩

/-- The last specified handle pays for the sole consolidation and reconstructs the minimum. -/
def close (q : Queue n W) (x : Site n) (capacity : Nat) : Result n W :=
  let r := raised q x
  ⟨finish r x capacity, 1 + (expose q.forest x).cuts + actualDeleteWork r x capacity⟩

def eraseTail (capacity : Nat) (q : Queue n W) (x : Site n) : List (Site n) → Result n W
  | [] => close q x capacity
  | y :: ys =>
    let first := discard q x
    let tail := eraseTail capacity first.queue y ys
    ⟨tail.queue, first.work + tail.work⟩

def erase (capacity : Nat) (q : Queue n W) : List (Site n) → Result n W
  | [] => ⟨q, 0⟩
  | x :: xs => eraseTail capacity q x xs

omit [LinearOrder W] in
private theorem discard_live (q : Queue n W) (x y : Site n) :
    (discard q x).queue.forest.live.get y = if y=x then false else q.forest.live.get y := by
  change (afterPromotion (raised q x).forest x).live.get y = _
  rw [HeapDeleteMin.promotionLive,expose_live]

omit [LinearOrder W] in
private theorem discard_key (q : Queue n W) (x y : Site n) :
    (discard q x).queue.key.get y = if y=x then none else q.key.get y :=
  HeapDeleteMin.remainingKey (raised q x) x y

omit [LinearOrder W] in
private theorem discard_subset (q : Queue n W) (x : Site n) : ParentSubset q.forest (discard q x).queue.forest := by
  intro y b owner
  change (afterPromotion (raised q x).forest x).parent.get y = some b at owner
  rw [HeapDeleteMin.promotionParent] at owner
  by_cases child : y ∈ readChildren (raised q x).forest x
  · simp [child] at owner
  · exact expose_subset q x y b (by simpa [child] using owner)

private theorem discard_spec {q : Queue n W} (valid : Stable q) (x : Site n) (live : q.forest.live.get x = true) :
    Stable (discard q x).queue ∧
      (discard q x).work + workPotential (discard q x).queue.forest ≤
        workPotential q.forest + 30 + 9*(readChildren q.forest x).length := by
  let r := raised q x
  obtain ⟨openValid,root,cutFee⟩ := expose_spec valid x live
  have ready : Ready r x := openValid.cert.ready x root openValid.parents openValid.ordered openValid.keyLive
  have cert := openValid.cert.afterPromotion x root
  refine ⟨⟨cert, HeapDeleteMin.afterPromotion_parents ready, ?_, ?_⟩, ?_⟩
  · intro a b u v edge ka kb
    have ha : a ≠ x := by intro same; simp [discard_key,same] at ka
    have hb : b ≠ x := by intro same; simp [discard_key,same] at kb
    exact valid.ordered a b u v (discard_subset q x a b edge)
      (by simpa only [discard_key,ite_eq_right ha] using ka)
      (by simpa only [discard_key,ite_eq_right hb] using kb)
  · intro v
    rw [discard_live,discard_key]
    by_cases same : v=x <;> simp [same,valid.keyLive]
  · obtain ⟨oldRows,_⟩ := valid.cert
    obtain ⟨newRows,_⟩ := openValid.cert
    have decrease := degree_le oldRows newRows (expose_subset q x) (fun v => by rw [expose_live]; exact id) x
    have fee := HeapDeleteCost.promotion_credit ready
    change (2 + (expose q.forest x).cuts + 2*(readChildren r.forest x).length) +
      7*potential (afterPromotion r.forest x) ≤ 7*potential q.forest + 30 + 9*(readChildren q.forest x).length
    change (expose q.forest x).cuts + potential r.forest ≤ _ at cutFee
    change (readChildren r.forest x).length ≤ _ at decrease
    omega

private theorem close_spec {q : Queue n W} (valid : Stable q) (x : Site n) (live : q.forest.live.get x = true)
    (capacity B : Nat) (bound : (liveSet q.forest).card ≤ B) (enough : bucketCapacity B ≤ capacity) :
    let result := close q x capacity
    Invariant result.queue ∧ Certified result.queue.forest ∧
    (∀ y, result.queue.key.get y = if y=x then none else q.key.get y) ∧
    result.work + workPotential result.queue.forest ≤ workPotential q.forest + 16*capacity + 32 := by
  let r := raised q x
  obtain ⟨openValid,root,cutFee⟩ := expose_spec valid x live
  have ready : Ready r x := openValid.cert.ready x root openValid.parents openValid.ordered openValid.keyLive
  obtain ⟨rows,_⟩ := openValid.cert
  obtain ⟨parents,order⟩ := HeapReadiness.finish_order ready capacity
  have same : liveSet r.forest = liveSet q.forest := by
    apply Finset.ext
    intro y
    simp only [liveSet,Finset.mem_filter,Finset.mem_univ,true_and,r,expose_live]
  have fee := HeapDeleteCost.actualDeleteWork_amortized ready openValid.cert capacity (same ▸ bound) enough
  refine ⟨⟨HeapReadiness.finish_rows rows x capacity ready,parents,order,HeapReadiness.finish_key_live ready capacity,
    HeapDeleteMin.finish_minimum ready capacity,
    fun v least => (HeapReadiness.finish_ready rows ready capacity v least).root⟩,
    openValid.cert.finish x capacity root openValid.parents openValid.ordered openValid.keyLive,
    fun y => HeapDeleteMin.remainingKey r x y, ?_⟩
  change 1 + (expose q.forest x).cuts + actualDeleteWork r x capacity + workPotential (finish r x capacity).forest
    ≤ workPotential q.forest + 16*capacity + 32
  change (expose q.forest x).cuts + potential r.forest ≤ _ at cutFee
  unfold workPotential at fee ⊢
  omega

private theorem eraseTail_spec {q : Queue n W} (valid : Stable q) (x : Site n) (xs : List (Site n))
    (distinct : (x :: xs).Nodup) (live : ∀ v ∈ x :: xs, q.forest.live.get v = true)
    (capacity B : Nat) (bound : (liveSet q.forest).card ≤ B) (enough : bucketCapacity B ≤ capacity) :
    let result := eraseTail capacity q x xs
    Invariant result.queue ∧ Certified result.queue.forest ∧
    (∀ v, result.queue.key.get v = if v ∈ x :: xs then none else q.key.get v) ∧
    result.work + workPotential result.queue.forest ≤ workPotential q.forest + 16*capacity +
      32*(x::xs).length + 9*((x::xs).map (fun v => (readChildren q.forest v).length)).sum := by
  induction xs generalizing q x with
  | nil =>
    obtain ⟨final,cert,keys,work⟩ := close_spec valid x (live x (by simp)) capacity B bound enough
    refine ⟨final,cert,fun v => ?_, ?_⟩
    · simpa [eraseTail] using keys v
    · simp only [eraseTail,List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
  | cons y ys ih =>
    let next := (discard q x).queue
    obtain ⟨nextValid,fee⟩ := discard_spec valid x (live x (by simp))
    have survivors (v : Site n) (member : v ∈ y :: ys) : next.forest.live.get v = true := by
      have different : v ≠ x := fun eq => (List.nodup_cons.mp distinct).1 (eq ▸ member)
      exact (discard_live q x v).trans (by rw [ite_eq_right different]; exact live v (List.mem_cons_of_mem _ member))
    have subset : liveSet next.forest ⊆ liveSet q.forest := by
      intro v member
      have surviving : (discard q x).queue.forest.live.get v = true := (Finset.mem_filter.mp member).2
      rw [discard_live] at surviving
      split at surviving <;> simp_all [liveSet]
    have bound' := (Finset.card_le_card subset).trans bound
    obtain ⟨final,cert,keys,paid⟩ :=
      ih nextValid y (List.nodup_cons.mp distinct).2 survivors bound'
    refine ⟨final,cert,fun v => ?_, ?_⟩
    · change (eraseTail capacity next y ys).queue.key.get v = _
      rw [keys]
      rw [discard_key]
      by_cases same : v=x <;> by_cases inside : v∈y::ys <;> simp [same,inside]
    · obtain ⟨oldRows,_⟩ := valid.cert
      obtain ⟨newRows,_⟩ := nextValid.cert
      have degree (v : Site n) : (readChildren next.forest v).length ≤ (readChildren q.forest v).length :=
        degree_le oldRows newRows (discard_subset q x) (fun z active => by
          rw [discard_live] at active
          split at active <;> simp_all) v
      have tailCost (zs : List (Site n)) :
          (zs.map (fun v => (readChildren next.forest v).length)).sum ≤
            (zs.map (fun v => (readChildren q.forest v).length)).sum := by
        induction zs with
        | nil => exact le_rfl
        | cons z zs it => exact Nat.add_le_add (degree z) it
      have compare := tailCost (y::ys)
      change (discard q x).work + (eraseTail capacity next y ys).work +
        workPotential (eraseTail capacity next y ys).queue.forest ≤ _
      change (discard q x).work + workPotential next.forest ≤ _ at fee
      dsimp only [next] at fee compare ⊢
      simp only [List.length_cons,List.map_cons,List.sum_cons] at paid compare ⊢
      omega

/-- All other keys survive, the cached minimum and loss history are again valid, and all
root scans and links are paid for. The input upper bound can be the owner's capacity. -/
theorem specified {q : Queue n W} (valid : Invariant q) (cert : Certified q.forest) (targets : List (Site n))
    (distinct : targets.Nodup) (live : ∀ x ∈ targets, q.forest.live.get x = true)
    (B : Nat) (bound : (liveSet q.forest).card ≤ B) :
    let k := targets.length
    let result := erase (bucketCapacity B) q targets
    Invariant result.queue ∧ Certified result.queue.forest ∧
    (∀ v, result.queue.key.get v = if v ∈ targets then none else q.key.get v) ∧
    result.work + workPotential result.queue.forest ≤ workPotential q.forest +
      16*bucketCapacity B + 32*k + 9*((3*(B/k).log2+9)*k) := by
  cases targets with
  | nil => simpa [erase] using And.intro valid cert
  | cons x xs =>
    let batch := x::xs
    have card : batch.toFinset.card = batch.length := List.toFinset_card_of_nodup distinct
    have included : batch.toFinset ⊆ liveSet q.forest := fun v mem =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,live v (List.mem_toFinset.mp mem)⟩
    have positive : 0 < batch.length := by simp [batch]
    have total := cert.batch_reads batch.toFinset included (card ▸ positive)
    rw [List.sum_toFinset _ distinct,card] at total
    have ratioBound : (liveSet q.forest).card / batch.length ≤ B / batch.length := Nat.div_le_div_right bound
    have larger : ((liveSet q.forest).card / batch.length).log2 ≤ (B / batch.length).log2 := by
      by_cases zero : (liveSet q.forest).card / batch.length = 0
      · simp [zero]
      · have positiveRatio := (Nat.pos_of_ne_zero zero).trans_le ratioBound
        exact (Nat.le_log2 positiveRatio.ne').mpr ((Nat.log2_self_le zero).trans ratioBound)
    obtain ⟨final,history,keys,work⟩ := eraseTail_spec ⟨cert,valid.parents,valid.ordered,valid.keyLive⟩
      x xs distinct live (bucketCapacity B) B bound le_rfl
    refine ⟨final,history,keys,?_⟩
    dsimp only [erase]
    have ratio := Nat.mul_le_mul_right batch.length (Nat.add_le_add_right (Nat.mul_le_mul_left 3 larger) 9)
    have paid := total.trans ratio
    dsimp only [batch] at paid
    omega

open HeapThresholdReport (roots)

private theorem root_rows {q : Queue n W} (valid : Stable q) :
    (roots q).Nodup ∧ ∀ v, v ∈ roots q ↔ Root q.forest v := by
  obtain ⟨r,_⟩ := valid.cert
  rw [roots,r.read_roots]
  exact ⟨r.unique none,r.owns none⟩

private theorem retained_root {old new : Forest n} (subset : ParentSubset old new)
    {v : Site n} (root : Root old v) (survives : new.live.get v = true) : Root new v := by
  refine ⟨survives, ?_⟩
  cases eq : new.parent.get v with
  | none => rfl
  | some p =>
    have e := subset v p eq
    simp [root.2] at e

private theorem discard_roots {q : Queue n W} (valid : Stable q) (x : Site n) (live : q.forest.live.get x = true) :
    (roots q).length ≤ (roots (discard q x).queue).length + 1 := by
  obtain ⟨before,old⟩ := root_rows valid
  obtain ⟨after,new⟩ := root_rows (discard_spec valid x live).1
  rw [← List.toFinset_card_of_nodup before, ← List.toFinset_card_of_nodup after]
  apply le_trans _ (Finset.card_insert_le x _)
  apply Finset.card_le_card
  intro v mem
  by_cases same : v=x
  · exact Finset.mem_insert.mpr (.inl same)
  · have was := (old v).mp (List.mem_toFinset.mp mem)
    have on : (discard q x).queue.forest.live.get v = true := by rw [discard_live,ite_eq_right same]; exact was.1
    exact Finset.mem_insert.mpr (.inr (List.mem_toFinset.mpr
      ((new v).mpr (retained_root (discard_subset q x) was on))))

private theorem close_roots {q : Queue n W} (valid : Stable q) (x : Site n) (live : q.forest.live.get x = true)
    (capacity : Nat) : (roots q).length ≤ (close q x capacity).work := by
  obtain ⟨before,old⟩ := root_rows valid
  obtain ⟨after,new⟩ := root_rows (expose_spec valid x live).1
  have inclusion : (roots q).toFinset ⊆ (roots (raised q x)).toFinset := by
    intro v mem
    have was := (old v).mp (List.mem_toFinset.mp mem)
    exact List.mem_toFinset.mpr ((new v).mpr (retained_root (expose_subset q x) was (by rw [expose_live]; exact was.1)))
  have count := Finset.card_le_card inclusion
  rw [List.toFinset_card_of_nodup before, List.toFinset_card_of_nodup after] at count
  unfold roots at count ⊢
  simp only [close,actualDeleteWork]
  omega

private theorem eraseTail_roots {q : Queue n W} (valid : Stable q) (x : Site n) (xs : List (Site n))
    (distinct : (x :: xs).Nodup) (live : ∀ v ∈ x :: xs, q.forest.live.get v = true) (capacity : Nat) :
    (roots q).length ≤ (eraseTail capacity q x xs).work := by
  induction xs generalizing q x with
  | nil => exact close_roots valid x (live x (by simp)) capacity
  | cons y ys ih =>
    have on := live x (by simp)
    have rest := ih (discard_spec valid x on).1 y (List.nodup_cons.mp distinct).2 (by
      intro v member
      have different : v ≠ x := fun same => (List.nodup_cons.mp distinct).1 (same ▸ member)
      rw [discard_live,ite_eq_right different]
      exact live v (List.mem_cons_of_mem _ member))
    have count := discard_roots valid x on
    change _ ≤ (discard q x).work + (eraseTail capacity (discard q x).queue y ys).work
    have step : 1 ≤ (discard q x).work := by simp only [discard]; omega
    omega

/-- A positive deletion pays for a complete read of the original root row. Before the
single consolidation, each splice can destroy at most its single designated root. -/
theorem roots_paid {q : Queue n W} (valid : Invariant q) (cert : Certified q.forest) (targets : List (Site n))
    (distinct : targets.Nodup) (live : ∀ x ∈ targets, q.forest.live.get x = true)
    (positive : 0 < targets.length) (capacity : Nat) : (roots q).length ≤ (erase capacity q targets).work := by
  cases targets with
  | nil => simp at positive
  | cons x xs => exact eraseTail_roots ⟨cert,valid.parents,valid.ordered,valid.keyLive⟩ x xs distinct live capacity

end UndirectedSSSP.HeapBatchErase

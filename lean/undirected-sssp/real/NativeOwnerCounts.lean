import NativeDonorCharges

/-! Direct-indexed source-population counters. A new child appends exactly the
number of tickets actually routed to that child by its physical initialization
and live decrease receipts. Its slot keeps that value after later descendants
or final releases. Thus the master capacity needs no scan of old histories. -/

namespace UndirectedSSSP.NativeOwnerCounts

open HandledHeap (Site liveSet)
open NativeOwnerLedger (Route Hook Stop dispatch deliver members)
open NativeCohortGrowth (hist)
open NativeOwnerCoherence (Coherent)

variable {n : Nat}

def childCount (s : Vector Route n) (h : Hook n) : Nat :=
  h.handles.countP fun x => NativeDonorLedger.descends h (s.get x) x

def advance (counts : Array Nat) (s : Vector Route n) (h : Hook n) : Array Nat :=
  counts.push (childCount s h)

def lookup (counts : Array Nat) (parent : Nat) : Nat := counts[parent]?.getD 0

structure Accurate (counts : Array Nat) (s : Vector Route n) (pool : Finset (Site n)) (serial : Nat) : Prop where
  size : counts.size=serial
  read : ∀ x ∈ pool, (s.get x).ready=false →
    counts[(s.get x).owner]?=some (members pool (hist s) (hist s x)).card

theorem initial {g : MarkTree.Tree ℝ} (idx : NativeCutPatches.Index g) (address : Site n → MarkTree.Site g)
    (lo : Nat) (pool : Finset (Site n)) : Accurate #[pool.card] (NativeOwnerLedger.seed idx address 0 lo) pool 1 := by
  have read (x : Site n) :
      (NativeOwnerLedger.seed idx address 0 lo).get x=⟨NativeWarmPaths.lightChildren idx (address x) lo,[],0,false⟩ :=
    Vector.getElem_ofFn x.isLt
  exact ⟨rfl,by simp [read,members,hist]⟩

private theorem child_count (s : Vector Route n) (h : Hook n) (unique : h.handles.Nodup) :
    childCount s h=(NativeDonorLedger.group h s (.child h.child)).card := by
  let test := fun x => NativeDonorLedger.descends h (s.get x) x
  have same : (h.handles.filter test).toFinset=NativeDonorLedger.group h s (.child h.child) := by
    ext x
    cases d : NativeDonorLedger.descends h (s.get x) x <;>
      simp [test,NativeDonorLedger.group,NativeDonorLedger.stop,d]
  rw [childCount,List.countP_eq_length_filter,←same,List.toFinset_card_of_nodup (unique.filter _)]

theorem update {s : Vector Route n} {pool : Finset (Site n)} {counts : Array Nat} (h : Hook n)
    (cache : Accurate counts s pool h.child) (coherent : Coherent s pool h.child) (unique : h.handles.Nodup)
    (owned : ∀ x∈h.handles, x∈pool ∧ (s.get x).ready=false ∧ (s.get x).owner=h.parent) :
    Accurate (advance counts s h) (deliver s h) pool (h.child+1) := by
  obtain ⟨path,whereAt⟩ := coherent.paths
  let source := path h.parent
  have residents (x : Site n) (inBatch : x∈h.handles) :
      x ∈ pool ∧ (s.get x).ready=false ∧ (s.get x).owner=h.parent ∧ (s.get x).history=source := by
    obtain ⟨inPool,live,parent⟩ := owned x inBatch
    exact ⟨inPool,live,parent,by simpa [hist,source,parent] using (whereAt x inPool live).2⟩
  have child := NativeDonorLedger.exact_groups unique coherent.fresh residents (.child h.child) rfl
  have counted : childCount s h = (members pool (hist (deliver s h)) (.child h.child::source)).card := by
    exact (child_count s h unique).trans (congrArg Finset.card child).symm
  refine ⟨by simp [advance,cache.size],?_⟩
  intro x reg live
  have reading := NativeDonorLedger.deliver_read h unique s x
  have old (same : (deliver s h).get x=s.get x) :
      (advance counts s h)[((deliver s h).get x).owner]? = some (members pool (hist (deliver s h)) (hist (deliver s h) x)).card := by
    have active : (s.get x).ready=false := by rwa [same] at live
    have past := (whereAt x reg active).1
    have older : NativeCohortGrowth.older (hist s x) h.child := coherent.fresh x reg
    have stable := NativeCohortGrowth.frozen h unique s pool (hist s x) older
    have word : hist (deliver s h) x=hist s x := congrArg Route.history same
    calc
      (advance counts s h)[((deliver s h).get x).owner]? = counts[(s.get x).owner]? := by
        rw [same,advance,Array.getElem?_push,cache.size,ite_eq_right past.ne]
      _ = some (members pool (hist (deliver s h)) (hist (deliver s h) x)).card := by
        rw [word,stable]
        exact cache.read x reg active
  by_cases moved : x∈h.handles
  · rw [ite_eq_left moved] at reading
    have active : (dispatch h x (s.get x)).ready=false := reading ▸ live
    rcases NativeOwnerCoherence.still_active h x _ active with ⟨same,_⟩ | ⟨_,_,current,new⟩
    · exact old (reading.trans same)
    · have row := (residents x moved).2.2.2
      have word : hist (deliver s h) x = .child h.child::source := by
        change ((deliver s h).get x).history=_
        rw [reading,new,row]
      rw [word,reading,current,advance,Array.getElem?_push,cache.size,ite_eq_left rfl,counted]
  · exact old (by simpa [moved] using reading)

/-- The queue's actual parent tag indexes a capacity justified by every current
resident. This supplies the denominator of the global donor/restoration theorem. -/
theorem covers {s : Vector Route n} {pool : Finset (Site n)} {counts : Array Nat} {serial : Nat}
    (valid : Accurate counts s pool serial) (parent : Nat) {W : Type*} (q : HandledHeap.Queue n W)
    (resident : ∀ x∈liveSet q.forest, x∈pool ∧ (s.get x).ready=false ∧ (s.get x).owner=parent) :
    ∀ x∈liveSet q.forest, lookup counts parent ≤ (members pool (hist s) (hist s x)).card := by
  intro x member
  obtain ⟨reg,live,own⟩ := resident x member
  rw [lookup,←own,valid.read x reg live]
  rfl

end UndirectedSSSP.NativeOwnerCounts

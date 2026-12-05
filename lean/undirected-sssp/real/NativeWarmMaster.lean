import NativeWarmResidency
import HeapThresholdDrain

/-! The §9 warm master is a handled linking heap on tagged keys. Looking up a
winner reads only the cached minimum. Installs and reductions use the concrete
constant-amortized operations. A detach or upward correction erases the specified
handle, consolidates, and if needed reinstalls the same group handle. -/

noncomputable section
namespace UndirectedSSSP.NativeWarmMaster

open HandledHeap
open HeapDegreeHistory (Certified bucketCapacity)
open HeapOfferReadiness (Invariant)
open HeapDeleteCost (workPotential)
open NativeWarmKeys (Key exactKey)
open NativeWarmProjection (Position)
open NativeWarmResidency (Entry)

variable {n : Nat}

structure Valid {W : Type*} [LinearOrder W] (q : Queue n W) : Prop where
  heap : Invariant q
  degrees : Certified q.forest

theorem blank_valid (n : Nat) : Valid (blank n Key) :=
  ⟨HeapOfferReadiness.blank_invariant ..,HeapDegreeHistory.empty_certified n⟩

/-- A failed poll performs one cached key comparison independently of the number
of live groups, including any groups suppressed at infinity. -/
def poll (q : Queue n Key) (p : Position) : Option (Site n) := do
  let x ← q.minimum
  let price ← q.key.get x
  if price ≤ exactKey p then some x else none

theorem poll_none {q : Queue n Key} (good : Valid q) (p : Position) :
    poll q p = none ↔ ∀ x price, q.key.get x = some price → ¬ price ≤ exactKey p := by
  obtain hm := good.heap.minimum
  cases hx : q.minimum with
  | none =>
    simp only [hx,Minimum] at hm
    simp [poll,hx,hm]
  | some x =>
    simp only [hx,Minimum] at hm
    obtain ⟨price,key,best⟩ := hm
    by_cases pass : price ≤ exactKey p
    · constructor
      · intro contradiction
        simp [poll,hx,key,pass] at contradiction
      · intro noCandidate
        exact (noCandidate x price key pass).elim
    · constructor
      · exact fun _ y v k admitted => pass ((best y v k).trans admitted)
      · intro _
        simp [poll,hx,key,pass]

theorem poll_some {q : Queue n Key} (good : Valid q) {p : Position} {x : Site n}
    (found : poll q p = some x) : q.minimum = some x ∧ ∃ k, q.key.get x = some k ∧ k ≤ exactKey p := by
  cases hm : q.minimum with
  | none => simp [poll,hm] at found
  | some y =>
    have min := good.heap.minimum
    simp only [hm,Minimum] at min
    obtain ⟨k,ky,_⟩ := min
    by_cases pass : k ≤ exactKey p
    · have eq : y=x := Option.some.inj (by simpa [poll,hm,ky,pass] using found)
      subst x
      exact ⟨rfl,k,ky,pass⟩
    · simp [poll,hm,ky,pass] at found

structure Change (n : Nat) (W : Type := Key) where
  queue : Queue n W
  work : Nat
  rebuild : Bool

variable {W : Type} [LinearOrder W]

def assign (P : Nat) (q : Queue n W) (x : Site n) (newKey : Option W) : Change n W :=
  match q.key.get x,newKey with
  | none,none => ⟨q,1,false⟩
  | none,some u => ⟨insert q x u,1,false⟩
  | some _,none =>
    let done := HeapBatchErase.erase (bucketCapacity P) q [x]
    ⟨done.queue,1+done.work,true⟩
  | some v,some u =>
    if u ≤ v then
      let down := decrease q x u
      ⟨down.1,1+down.2,false⟩
    else
      let done := HeapBatchErase.erase (bucketCapacity P) q [x]
      ⟨insert done.queue x u,2+done.work,true⟩

private theorem read_write (keys : Vector A n) (x y : Site n) (v : A) :
    (keys.set x.val v x.isLt).get y = if y=x then v else keys.get y := by
  by_cases eq : y=x
  · subst y
    exact (Vector.getElem_set_self x.isLt).trans (by simp)
  · rw [ite_eq_right eq]
    exact Vector.getElem_set_ne x.isLt y.isLt (fun h => eq (Fin.ext h.symm))

private theorem absent {q : Queue n W} (good : Valid q) {x : Site n} (empty : q.key.get x=none) :
    q.forest.live.get x=false := by
  cases h : q.forest.live.get x with
  | false => rfl
  | true => obtain ⟨k,seen⟩ := (good.heap.keyLive x).mp h; simp [empty] at seen

private theorem insert_ok {q : Queue n W} (good : Valid q) (x : Site n) (k : W)
    (fresh : q.forest.live.get x=false) :
    Valid (insert q x k) ∧ (∀ y, (insert q x k).key.get y = if y=x then some k else q.key.get y) ∧
    workPotential (insert q x k).forest = workPotential q.forest+7 := by
  refine ⟨⟨HeapOfferReadiness.insert_invariant good.heap x k fresh,good.degrees.insert x good.heap.parents fresh⟩,
    fun y => read_write q.key x y (some k),?_⟩
  change 7*potential (insertRoot q.forest x) = 7*potential q.forest+7
  rw [insertRoot_credit _ _ fresh]
  omega

private theorem remove_ok {q : Queue n W} (good : Valid q) (x : Site n) (on : q.forest.live.get x=true)
    (P : Nat) (bound : (liveSet q.forest).card ≤ P) :
    let done := HeapBatchErase.erase (bucketCapacity P) q [x]
    Valid done.queue ∧ (∀ y, done.queue.key.get y=if y=x then none else q.key.get y) ∧
    done.work + workPotential done.queue.forest ≤ workPotential q.forest + 257*(P.log2+1) := by
  have live : ∀ z ∈ [x], q.forest.live.get z=true := by simpa
  have correct := HeapBatchErase.specified good.heap good.degrees [x] (by simp) live P bound
  have cost := HeapThresholdDrain.specified_cost good.heap good.degrees [x] (by simp) live P bound
  exact ⟨⟨correct.1,correct.2.1⟩,by simpa using correct.2.2.1,by simpa [HeapThresholdDrain.price] using cost⟩

/-- The physical rebuild flag distinguishes exactly the logarithmic updates. Its
other updates have a constant bound independent of ownership and occupancy. -/
theorem assign_spec {q : Queue n W} (good : Valid q) (P : Nat) (bound : (liveSet q.forest).card ≤ P)
    (x : Site n) (newKey : Option W) :
    let done := assign P q x newKey
    Valid done.queue ∧ (∀ y, done.queue.key.get y=if y=x then newKey else q.key.get y) ∧
    done.work + workPotential done.queue.forest ≤ workPotential q.forest + 30 +
      (if done.rebuild then 257*(P.log2+1) else 0) := by
  cases old : q.key.get x with
  | none =>
    cases newKey with
    | none =>
      simp only [assign,old,↓reduceIte,Bool.false_eq_true,Nat.add_zero]
      refine ⟨good,fun y => ?_,by omega⟩
      by_cases same : y=x <;> simp [same,old]
    | some u =>
      obtain ⟨ok,reads,cost⟩ := insert_ok good x u (absent good old)
      simp only [assign,old,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
      exact ⟨ok,reads,by omega⟩
  | some v =>
    have on := (good.heap.keyLive x).mpr ⟨v,old⟩
    cases newKey with
    | none =>
      obtain ⟨ok,reads,cost⟩ := remove_ok good x on P bound
      simp only [assign,old,↓reduceIte]
      exact ⟨ok,reads,by omega⟩
    | some u =>
      by_cases low : u ≤ v
      · have ok : Valid (decrease q x u).1 :=
          ⟨HeapOfferReadiness.decrease_invariant good.heap x v u on old low,good.degrees.decrease x u good.heap.parents on⟩
        have cost := HeapDeleteCost.scale_credit (decrease_credit q x u good.heap.parents on)
        simp only [assign,old,low,↓reduceIte,Bool.false_eq_true,Nat.add_zero]
        exact ⟨ok,fun y => read_write q.key x y (some u),by omega⟩
      · let clean := HeapBatchErase.erase (bucketCapacity P) q [x]
        obtain ⟨ok,reads,cost⟩ := remove_ok good x on P bound
        have gone : clean.queue.key.get x=none := by simpa [clean] using reads x
        obtain ⟨ok',reads',inserted⟩ := insert_ok ok x u (absent ok gone)
        simp only [assign,old,low,↓reduceIte]
        refine ⟨ok',fun y => ?_,by omega⟩
        rw [reads',reads]
        split <;> rfl

/-- An update of a resident proxy after a decreased donor minimum never
invokes a logarithmic rebuild, including both cases of re-tentativizing. -/
theorem decrease_no_rebuild (P : Nat) (q : Queue n Key) (x : Site n) (e : Entry) (value : ℝ)
    (key : q.key.get x = some e.key) (valid : e.Sound) :
    (assign P q x (some (e.reduce value).key)).rebuild = false := by
  simp [assign,key,(NativeWarmResidency.reduce_sound e valid value).2]

end UndirectedSSSP.NativeWarmMaster

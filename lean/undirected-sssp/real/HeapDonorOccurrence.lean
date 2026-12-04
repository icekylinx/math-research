import HeapThresholdDrain
import TransferAccounting

/-! A donor during one matched child occurrence. Its first sweep removes every currently
qualifying handle. A later qualifying decrease emits one transfer while keeping the old
physical key. Expiry deletes all such handles in one batch. The same direct-address marks
are available for the next occurrence after clearing just the cleanup list. -/

namespace UndirectedSSSP.HeapDonorOccurrence

open HandledHeap
open HeapOfferReadiness (Invariant)
open HeapDegreeHistory (Certified bucketCapacity)
open HeapThresholdReport (Downward)
open HeapThresholdDrain (drain price)
open HeapDeleteCost (workPotential)

variable {n : Nat} {W : Type*} [LinearOrder W]

structure Opened (n : Nat) (W : Type*) where
  donor : Queue n W
  marked : Vector Bool n
  cleanup : List (Site n)

structure Initial (n : Nat) (W : Type*) where
  opened : Opened n W
  released : List (Site n)
  work : Nat

def start (P : Nat) (q : Queue n W) (admit : W → Bool) (marks : Vector Bool n) : Initial n W :=
  let first := drain P q admit
  ⟨⟨first.queue,marks,[]⟩,first.handles,first.work⟩

private def writeMark (bits : Vector Bool n) (v : Site n) (b : Bool) := bits.set v.val b v.isLt

private theorem read_mark (bits : Vector Bool n) (v x : Site n) (b : Bool) :
    (writeMark bits v b).get x = if x=v then b else bits.get x := by
  by_cases same : x=v
  · subst x; exact (Vector.getElem_set_self v.isLt).trans (by simp)
  · have ne : v.val ≠ x.val := fun eq => same (Fin.ext eq.symm)
    rw [ite_eq_right same]
    exact Vector.getElem_set_ne v.isLt x.isLt ne

structure Update (n : Nat) (W : Type*) where
  opened : Opened n W
  moved : Option (Site n × W)
  work : Nat

/-- A marked handle belongs logically to its new owner. For a late transfer the donor
keeps the old key unchanged. Physical decreases outside the fixed cut stay in the donor. -/
def offer (admit : W → Bool) (s : Opened n W) (x : Site n) (k : W) : Update n W :=
  if s.marked.get x then ⟨s,none,1⟩ else
  match s.donor.key.get x with
  | none => ⟨s,none,1⟩
  | some old =>
    if k < old then
      if admit k then
        ⟨{s with marked := writeMark s.marked x true, cleanup := x::s.cleanup},some (x,k),1⟩
      else
        let changed := decrease s.donor x k
        ⟨{s with donor := changed.1},none,1+changed.2⟩
    else ⟨s,none,1⟩

/-- The physical donor set is stable between the first sweep and cleanup. Its stale
members remain live in the heap and have exactly one directly addressable cleanup entry. -/
structure Holds (s : Opened n W) (admit : W → Bool) (remaining : Finset (Site n)) : Prop where
  valid : Invariant s.donor
  cert : Certified s.donor.forest
  members : liveSet s.donor.forest = remaining
  outside : ∀ x w, s.donor.key.get x = some w → admit w = false
  bits : ∀ x, s.marked.get x = true ↔ x ∈ s.cleanup
  distinct : s.cleanup.Nodup
  pending : s.cleanup.toFinset ⊆ remaining

omit [LinearOrder W] in
private theorem live_iff (q : Queue n W) (x : Site n) : x ∈ liveSet q.forest ↔ q.forest.live.get x = true := by
  simp [liveSet]

private theorem after_keys {q r : Queue n W} (old : Invariant q) (new : Invariant r) (gone : List (Site n))
    (fields : ∀ x, r.key.get x = if x ∈ gone then none else q.key.get x) :
    liveSet r.forest = liveSet q.forest \ gone.toFinset := by
  ext x
  rw [live_iff, new.keyLive, Finset.mem_sdiff, live_iff, old.keyLive, List.mem_toFinset, fields]
  by_cases hit : x ∈ gone <;> simp [hit]

theorem start_holds {q : Queue n W} (valid : Invariant q) (cert : Certified q.forest) {admit : W → Bool}
    (down : Downward admit) (P : Nat) (bound : (liveSet q.forest).card ≤ P) (marks : Vector Bool n)
    (free : ∀ x, marks.get x = false) :
    let first := start P q admit marks
    Holds first.opened admit (liveSet q.forest \ first.released.toFinset) ∧ first.released.Nodup ∧
      (∀ x, x ∈ first.released ↔ ∃ w, q.key.get x = some w ∧ admit w = true) := by
  obtain ⟨next,hist,unique,hits,keys⟩ := HeapThresholdDrain.exact valid cert down P bound
  let rv := (drain P q admit).queue
  have fields (x : Site n) : rv.key.get x = if x ∈ (drain P q admit).handles then none else q.key.get x := by
    rw [show rv.key = (drain P q admit).queue.key from rfl,keys]
    by_cases inside : x ∈ (drain P q admit).handles
    · obtain ⟨w,val,ok⟩ := (hits x).mp inside
      simp [inside,val,ok,Option.filter]
    · cases val : q.key.get x with
      | none => simp [inside]
      | some w =>
        have notSeen : admit w ≠ true := fun yes => inside ((hits x).mpr ⟨w,val,yes⟩)
        cases ok : admit w <;> simp_all [Option.filter]
  refine ⟨⟨next,hist,after_keys valid next _ fields, ?_,fun x => by simp [start,free],.nil,by simp [start]⟩,
    unique,hits⟩
  intro x w actual
  change rv.key.get x = some w at actual
  rw [fields] at actual
  split at actual
  · contradiction
  · rename_i notSeen
    cases ok : admit w with
    | false => rfl
    | true => exact False.elim (notSeen ((hits x).mpr ⟨w,actual,ok⟩))

private theorem new_key (q : Queue n W) (x y : Site n) (k : W) :
    (decrease q x k).1.key.get y = if y=x then some k else q.key.get y := by
  change (q.key.set x.val (some k) x.isLt).get y = _
  by_cases same : y=x
  · subst y; exact (Vector.getElem_set_self x.isLt).trans (by simp)
  · have ne : x.val ≠ y.val := fun eq => same (Fin.ext eq.symm)
    rw [ite_eq_right same]
    exact Vector.getElem_set_ne x.isLt y.isLt ne

private theorem lower_members {q : Queue n W} (valid : Invariant q) {x : Site n} {old k : W}
    (existsKey : q.key.get x = some old) (lower : k ≤ old) :
    liveSet (decrease q x k).1.forest = liveSet q.forest := by
  have on := (valid.keyLive x).mpr ⟨old,existsKey⟩
  have changed := HeapOfferReadiness.decrease_invariant valid x old k on existsKey lower
  ext y
  rw [live_iff, changed.keyLive, live_iff, valid.keyLive, new_key]
  by_cases same : y=x
  · subst y; simp [existsKey]
  · simp [same]

/-- The returned event identifies the unique newly stale handle. Every branch,
including ordinary repeated decreases, pays constant amortized work. -/
theorem offer_step {s : Opened n W} {admit : W → Bool} {remaining : Finset (Site n)}
    (held : Holds s admit remaining) (x : Site n) (k : W) :
    let update := offer admit s x k
    Holds update.opened admit remaining ∧
    update.opened.cleanup = update.moved.toList.map Prod.fst ++ s.cleanup ∧
    update.work + 2*workPotential update.opened.donor.forest ≤ 2*workPotential s.donor.forest + 57 := by
  have unchanged : Holds s admit remaining ∧ s.cleanup = ([] : List (Site n)) ++ s.cleanup ∧
      1 + 2*workPotential s.donor.forest ≤ 2*workPotential s.donor.forest + 57 := ⟨held,rfl,by omega⟩
  unfold offer
  split
  · exact unchanged
  · rename_i notMarked
    split
    · exact unchanged
    · rename_i old existsKey
      split
      · rename_i less
        split
        · rename_i accepts
          have fresh : x ∉ s.cleanup := fun mem => notMarked ((held.bits x).mpr mem)
          have live := (held.valid.keyLive x).mpr ⟨old,existsKey⟩
          have member : x ∈ remaining := held.members ▸ (live_iff s.donor x).mpr live
          refine ⟨⟨held.valid,held.cert,held.members,held.outside,?_,List.nodup_cons.mpr ⟨fresh,held.distinct⟩,?_⟩,
            rfl,by dsimp only; omega⟩
          · intro y
            change (writeMark s.marked x true).get y = true ↔ y ∈ x :: s.cleanup
            rw [read_mark]
            by_cases same : y=x <;> simp [same,held.bits]
          · intro y mem
            rcases List.mem_cons.mp (List.mem_toFinset.mp mem) with same | rest
            · exact same ▸ member
            · exact held.pending (List.mem_toFinset.mpr rest)
        · rename_i outside
          have on := (held.valid.keyLive x).mpr ⟨old,existsKey⟩
          have good := HeapOfferReadiness.decrease_invariant held.valid x old k on existsKey less.le
          have history := held.cert.decrease x k held.valid.parents on
          refine ⟨⟨good,history,(lower_members held.valid existsKey less.le).trans held.members,?_,
            held.bits,held.distinct,held.pending⟩, rfl, ?_⟩
          · intro y w now
            change (decrease s.donor x k).1.key.get y = some w at now
            rw [new_key] at now
            by_cases same : y=x
            · rw [ite_eq_left same] at now
              obtain rfl := Option.some.inj now
              simpa using outside
            · exact held.outside y w (by simpa [same] using now)
          · have credit := decrease_credit s.donor x k held.valid.parents on
            change 1+(decrease s.donor x k).2 + 2*workPotential (decrease s.donor x k).1.forest ≤ _
            unfold workPotential
            omega
      · exact unchanged

structure Journal (n : Nat) (W : Type*) where
  opened : Opened n W
  moves : List (Site n × W)
  work : Nat

def updates (admit : W → Bool) (s : Opened n W) : List (Site n × W) → Journal n W
  | [] => ⟨s,[],0⟩
  | (x,k) :: rest =>
    let first := offer admit s x k
    let tail := updates admit first.opened rest
    ⟨tail.opened,first.moved.toList ++ tail.moves,first.work + tail.work⟩

theorem updates_spec {s : Opened n W} {admit : W → Bool} {remaining : Finset (Site n)}
    (held : Holds s admit remaining) (stream : List (Site n × W)) :
    let result := updates admit s stream
    Holds result.opened admit remaining ∧
    result.opened.cleanup = (result.moves.map Prod.fst).reverse ++ s.cleanup ∧
    result.work + 2*workPotential result.opened.donor.forest ≤
      2*workPotential s.donor.forest + 57*stream.length := by
  induction stream generalizing s with
  | nil => exact ⟨held,rfl,by simp [updates]⟩
  | cons event rest ih =>
    obtain ⟨x,k⟩ := event
    obtain ⟨new,notes,paid⟩ := offer_step held x k
    obtain ⟨final,records,cost⟩ := ih new
    refine ⟨final,?_,?_⟩
    · simp only [updates,List.map_append,List.reverse_append,List.append_assoc]
      rw [records,notes]
      cases (offer admit s x k).moved <;> simp
    · change (offer admit s x k).work + (updates admit (offer admit s x k).opened rest).work +
        2*workPotential (updates admit (offer admit s x k).opened rest).opened.donor.forest ≤ _
      simp only [List.length_cons]
      omega

def clear (flags : Vector Bool n) : List (Site n) → Vector Bool n
  | [] => flags
  | x::xs => clear (writeMark flags x false) xs

private theorem clear_read (flags : Vector Bool n) (xs : List (Site n)) (v : Site n) :
    (clear flags xs).get v = if v ∈ xs then false else flags.get v := by
  induction xs generalizing flags with
  | nil => simp [clear]
  | cons x xs ih =>
    rw [clear,ih,read_mark]
    by_cases same : v=x <;> by_cases rest : v∈xs <;> simp [same,rest]

structure Closed (n : Nat) (W : Type*) where
  donor : Queue n W
  marks : Vector Bool n
  work : Nat

def expire (P : Nat) (s : Opened n W) : Closed n W :=
  let result := HeapBatchErase.erase (bucketCapacity P) s.donor s.cleanup
  ⟨result.queue,clear s.marked s.cleanup,result.work+s.cleanup.length⟩

theorem expire_spec {s : Opened n W} {admit : W → Bool} {remaining : Finset (Site n)}
    (held : Holds s admit remaining) (P : Nat) (bound : remaining.card ≤ P) :
    let final := expire P s
    Invariant final.donor ∧ Certified final.donor.forest ∧
    (∀ x, final.marks.get x = false) ∧
    liveSet final.donor.forest = remaining \ s.cleanup.toFinset ∧
    (∀ x, final.donor.key.get x = if x ∈ s.cleanup then none else s.donor.key.get x) ∧
    final.work + 2*workPotential final.donor.forest ≤ 2*workPotential s.donor.forest + 515*price P s.cleanup.length := by
  have bounded := held.members ▸ bound
  have live (x : Site n) (mem : x ∈ s.cleanup) : s.donor.forest.live.get x = true := by
    apply (live_iff _ x).mp
    rw [held.members]
    exact held.pending (List.mem_toFinset.mpr mem)
  obtain ⟨new,cert,keys,_⟩ := HeapBatchErase.specified held.valid held.cert s.cleanup held.distinct live P bounded
  have paid := HeapThresholdDrain.specified_cost held.valid held.cert s.cleanup held.distinct live P bounded
  refine ⟨new,cert,?_,(after_keys held.valid new s.cleanup keys).trans (by rw [held.members]),keys,?_⟩
  · intro x
    change (clear s.marked s.cleanup).get x = false
    rw [clear_read]
    by_cases found : x ∈ s.cleanup
    · simp [found]
    · have low := (held.bits x).not.mpr found
      cases eq : s.marked.get x <;> simp_all
  · have flat : s.cleanup.length ≤ price P s.cleanup.length := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    change (HeapBatchErase.erase _ _ _).work + s.cleanup.length +
      2*workPotential (HeapBatchErase.erase _ _ _).queue.forest ≤ _
    omega

structure Run (n : Nat) (W : Type*) where
  first : List (Site n)
  late : List (Site n × W)
  final : Closed n W
  work : Nat

def run (P : Nat) (q : Queue n W) (admit : W → Bool) (marks : Vector Bool n) (stream : List (Site n × W)) :
    Run n W :=
  let first := start P q admit marks
  let mid := updates admit first.opened stream
  let last := expire P mid.opened
  ⟨first.released,mid.moves,last,first.work + mid.work + last.work⟩

def Run.released (r : Run n W) := r.first ++ r.late.map Prod.fst

/-- All resource counts here are observed outputs of the concrete two-batch execution.
A repeated decrease to a transferred ticket cannot contribute a second receipt.
Every other original handle survives physically, and the reusable mark bank is clear. -/
theorem run_account {q : Queue n W} (valid : Invariant q) (cert : Certified q.forest) {admit : W → Bool}
    (down : Downward admit) (P : Nat) (bound : (liveSet q.forest).card ≤ P) (marks : Vector Bool n)
    (free : ∀ x, marks.get x = false) (stream : List (Site n × W)) :
    let result := run P q admit marks stream
    let k := result.released.length
    result.released.Nodup ∧ result.released.toFinset ⊆ liveSet q.forest ∧
    liveSet result.final.donor.forest = liveSet q.forest \ result.released.toFinset ∧
    Invariant result.final.donor ∧ Certified result.final.donor.forest ∧ (∀ x, result.final.marks.get x = false) ∧
    result.work + 2*workPotential result.final.donor.forest ≤ 2*workPotential q.forest + 1 +
      57*stream.length + 523*(k*(P.log2-k.log2)+4*k) := by
  let first := start P q admit marks
  let rest := liveSet q.forest \ first.released.toFinset
  let mid := updates admit first.opened stream
  let later := mid.moves.map Prod.fst
  let result := run P q admit marks stream
  let removed := first.released ++ later
  obtain ⟨initial,unique,hits⟩ := start_holds valid cert down P bound marks free
  obtain ⟨openValid,logbook,offerCost⟩ := updates_spec initial stream
  have notes : mid.opened.cleanup = later.reverse := by
    change mid.opened.cleanup = later.reverse ++ [] at logbook
    simpa only [List.append_nil] using logbook
  have survivorBound : rest.card ≤ P := (Finset.card_le_card Finset.sdiff_subset).trans bound
  obtain ⟨endValid,endHistory,cleared,post,_,endCost⟩ := expire_spec openValid P survivorBound
  have inside (x : Site n) (late : x ∈ later) : x ∈ rest :=
    openValid.pending (List.mem_toFinset.mpr (notes ▸ List.mem_reverse.mpr late))
  have disjoint (x : Site n) (early : x ∈ first.released) (late : x ∈ later) : False :=
    (Finset.mem_sdiff.mp (inside x late)).2 (List.mem_toFinset.mpr early)
  have lateUnique : later.Nodup := List.nodup_reverse.mp (notes ▸ openValid.distinct)
  have allUnique : removed.Nodup :=
    List.nodup_append.mpr ⟨unique,lateUnique,fun x early y late same => disjoint x early (same ▸ late)⟩
  have allMembers : removed.toFinset ⊆ liveSet q.forest := by
    intro x mem
    rcases List.mem_append.mp (List.mem_toFinset.mp mem) with early | late
    · obtain ⟨w,key,_⟩ := (hits x).mp early
      exact (live_iff q x).mpr ((valid.keyLive x).mpr ⟨w,key⟩)
    · exact (Finset.mem_sdiff.mp (inside x late)).1
  refine ⟨allUnique,allMembers,?_,endValid,endHistory,cleared,?_⟩
  · change liveSet (expire P mid.opened).donor.forest = liveSet q.forest \ removed.toFinset
    rw [post,notes]
    ext x
    simp [removed,first,and_assoc]
  · have opening := HeapThresholdDrain.amortized valid cert down P bound
    have fits := (Finset.card_le_card allMembers).trans bound
    rw [List.toFinset_card_of_nodup allUnique] at fits
    let a := first.released.length
    let b := later.length
    have total : removed.length = a+b := List.length_append
    have divide := TransferAccounting.two_batches P a b (total ▸ fits)
    have combine : price P a + price P b ≤ (a+b)*(P.log2-(a+b).log2)+4*(a+b) := by
      unfold price
      rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.one_mul,
        Nat.mul_comm (P/a).log2 a,Nat.mul_comm (P/b).log2 b]
      omega
    change first.work + 2*workPotential first.opened.donor.forest ≤ 2*workPotential q.forest + 1 + 523*price P a at opening
    change mid.work + 2*workPotential mid.opened.donor.forest ≤
      2*workPotential first.opened.donor.forest + 57*stream.length at offerCost
    change (expire P mid.opened).work + 2*workPotential (expire P mid.opened).donor.forest ≤
      2*workPotential mid.opened.donor.forest + 515*price P mid.opened.cleanup.length at endCost
    rw [notes,List.length_reverse] at endCost
    change _ ≤ 2*workPotential mid.opened.donor.forest + 515*price P b at endCost
    change first.work + mid.work + (expire P mid.opened).work + 2*workPotential (expire P mid.opened).donor.forest ≤
      2*workPotential q.forest + 1 + 57*stream.length + 523*(removed.length*(P.log2-removed.length.log2)+4*removed.length)
    rw [total]
    omega

end UndirectedSSSP.HeapDonorOccurrence

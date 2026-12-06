import HandledPrimPass
import HeapDeleteCost

/-! Count the offers and extractions taken by indexed truncated Prim.
The work recursion follows the same control and state updates as the
executable pass and records no additional production state. -/

namespace UndirectedSSSP.HandledPrimCost

open TruncatedPrim (Graph Rows Dart Site head read)
open HandledPrim (State Agrees offer feed pull)
open HandledPrimInvariant (Good offer_good feed_good pull_good)
open HandledPrimGrowth (Growth Step peek put scan step advance oneGrowth)
open HeapDeleteCost (workPotential actualDeleteWork)
open HeapDegreeHistory (bucketCapacity)

variable {n m : Nat} {W : Type*} [LinearOrder W]

private def credit (s : State n m W) : Nat := workPotential s.queue.forest

private def offerComparison (g : Graph n m W) (s : State n m W) (d : Dart m) : Nat :=
  if (read s.darts (head g d)).isSome then 1 else 0

/-- One direct-address offer, its comparison when a dart is already
stored, and every physical cascading cut counted by the offer. -/
def feedWork (g : Graph n m W) : State n m W → List (Dart m) → Nat
  | _, [] => 0
  | s, d::ds =>
    let next := offer g s d
    1 + offerComparison g s d + next.2 + feedWork g next.1 ds

theorem feed_amortized {g : Graph n m W} {s : State n m W} (agrees : Agrees g s)
    (good : Good s) (ds : List (Dart m)) :
    feedWork g s ds + credit (feed g s ds).1 ≤ credit s + 30*ds.length := by
  induction ds generalizing s with
  | nil => simp [feedWork,feed]
  | cons d ds ih =>
    have first := HeapDeleteCost.scale_credit (HandledPrim.offer_credit agrees d good.queue.parents)
    have compare : offerComparison g s d ≤ 1 := by unfold offerComparison; split <;> omega
    have rest := ih (HandledPrim.offer_agrees agrees d) (offer_good agrees good d)
    change (offer g s d).2 + credit (offer g s d).1 ≤ credit s + 7*4 at first
    simp only [feedWork,feed,List.length_cons]
    omega

private def offers {g : Graph n m W} (rows : Rows g) (visited : Vector Bool n) (x : Site n) : List (Dart m) :=
  (rows.row x).filter fun d => !(visited.get (head g d))

private theorem scanner_bound {g : Graph n m W} (rows : Rows g) (visited : Vector Bool n)
    (x : Site n) {s : State n m W} (good : Good s) (agrees : Agrees g s) :
    feedWork g s (offers rows visited x) + credit (scan g rows visited s x).1 ≤
      credit s + 30*(rows.row x).length :=
  (feed_amortized agrees good (offers rows visited x)).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left 30 (List.length_filter_le _ _)) _)

/-- The successful step uses the actual removed handle for its extraction
charge, then counts the visited bit, row scan, and offers at that site. -/
def stepWork (g : Graph n m W) (rows : Rows g) (capacity : Nat)
    (visited : Vector Bool n) (s : State n m W) : Nat :=
  match s.queue.minimum,pull s capacity with
  | some handle, some (dart,next) =>
    let x := head g dart
    actualDeleteWork s.queue handle capacity + 1 + (rows.row x).length +
      feedWork g next (offers rows (put visited x) x)
  | _, _ => 0

private theorem pull_queue {s next : State n m W} {x : Site n} {capacity : Nat} {d : Dart m}
    (selected : s.queue.minimum = some x) (got : pull s capacity = some (d,next)) :
    next.queue = HeapDeleteMin.finish s.queue x capacity := by
  cases key : s.queue.key.get x with
  | none => simp [pull,HeapDeleteMin.deleteMin,selected,key] at got
  | some k =>
    cases stored : read s.darts x with
    | none => simp [pull,HeapDeleteMin.deleteMin,selected,key,stored] at got
    | some e =>
      simp only [pull,HeapDeleteMin.deleteMin,selected,key,Option.map_some,stored,Option.some.injEq,
        Prod.mk.injEq] at got
      obtain ⟨_,rfl⟩ := got
      rfl

theorem step_amortized {g : Graph n m W} (rows : Rows g) {s : State n m W} {visited : Vector Bool n}
    (good : Good s) (agrees : Agrees g s) {capacity B : Nat} (bounded : s.count ≤ B)
    (enough : bucketCapacity B ≤ capacity) {next : Step n m W}
    (ran : step g rows capacity visited s = some next) :
    Good next.state ∧ Agrees g next.state ∧
      stepWork g rows capacity visited s + credit next.state ≤
        credit s + 31*(rows.row (head g next.dart)).length + (16*capacity+4) := by
  cases readout : pull s capacity with
  | none => simp [step,readout] at ran
  | some entry =>
    obtain ⟨d,after⟩ := entry
    have held := pull_good good capacity d readout
    have correct := HandledPrim.pull_agrees agrees good.ready capacity d readout
    let now := put visited (head g d)
    let scanned := scan g rows now after (head g d)
    rw [step,readout] at ran
    have result : (⟨d,now,scanned.1,scanned.2⟩ : Step n m W) = next := Option.some.inj ran
    subst next
    refine ⟨feed_good correct held _,HandledPrim.feed_agrees correct _,?_⟩
    have offerPaid := scanner_bound rows now (head g d) held correct
    change feedWork g after (offers rows now (head g d)) + credit scanned.1 ≤ _ at offerPaid
    cases selected : s.queue.minimum with
    | none => simp [pull,HeapDeleteMin.deleteMin,selected] at readout
    | some x =>
      have heap := pull_queue selected readout
      have finite := (HandledPrimInvariant.live_card_eq_count agrees).trans_le bounded
      have deletePaid := HeapDeleteCost.actualDeleteWork_amortized (good.ready x selected)
        good.history capacity finite enough
      change actualDeleteWork s.queue x capacity + workPotential (HeapDeleteMin.finish s.queue x capacity).forest ≤
        credit s + 16*capacity+3 at deletePaid
      rw [← heap] at deletePaid
      change actualDeleteWork s.queue x capacity + credit after ≤ _ at deletePaid
      simp only [stepWork,selected,readout]
      change actualDeleteWork s.queue x capacity + 1 + (rows.row (head g d)).length +
        feedWork g after (offers rows now (head g d)) + credit scanned.1 ≤ _
      omega

/-- Follow the exact tests and resulting states of `advance`. Its stop
branches charge the final bounded set of control reads. -/
def advanceWork (g : Graph n m W) (rows : Rows g) (prior : Vector Bool n) (B capacity : Nat) :
    Nat → Vector Bool n → State n m W → Nat
  | 0, _, _ => 1
  | fuel+1, visited, s =>
    if B < s.count then 1
    else match peek s with
    | none => 1
    | some dart =>
      if prior.get (head g dart) then 1
      else match step g rows capacity visited s with
      | none => 1
      | some next => 1 + stepWork g rows capacity visited s + advanceWork g rows prior B capacity fuel next.visited next.state

/-- The original `advance` records one new vertex per successful removal
and the complete incident row length at that vertex. These actual counters
bound the cost recursion above. -/
theorem advance_amortized (g : Graph n m W) (rows : Rows g) (prior : Vector Bool n)
    (B capacity : Nat) (enough : bucketCapacity B ≤ capacity) (fuel : Nat) (visited : Vector Bool n)
    (s : State n m W) (kept : List (Fin m)) (sites : List (Site n)) (raw cuts : Nat)
    (good : Good s) (agrees : Agrees g s) :
    let result := advance g rows prior B capacity fuel visited s kept sites raw cuts
    Good result.state ∧ Agrees g result.state ∧ raw ≤ result.rawRows ∧ sites.length ≤ result.sites.length ∧
      advanceWork g rows prior B capacity fuel visited s + credit result.state ≤ credit s +
        31*(result.rawRows-raw) + (16*capacity+5)*(result.sites.length-sites.length) + 1 := by
  induction fuel generalizing visited s kept sites raw cuts with
  | zero => simp [advance,advanceWork,good,agrees,Nat.add_comm]
  | succ fuel ih =>
    by_cases over : B < s.count
    · simp [advance,advanceWork,over,good,agrees,Nat.add_comm]
    · cases cached : peek s with
      | none => simp [advance,advanceWork,over,cached,good,agrees,Nat.add_comm]
      | some d =>
        cases earlier : prior.get (head g d) with
        | true => simp [advance,advanceWork,over,cached,earlier,good,agrees,Nat.add_comm]
        | false =>
          cases performed : step g rows capacity visited s with
          | none => simp [advance,advanceWork,over,cached,earlier,performed,good,agrees,Nat.add_comm]
          | some next =>
            let x := head g next.dart
            let added := (rows.row x).length
            obtain ⟨held,agree,paid⟩ := step_amortized rows good agrees (Nat.le_of_not_gt over) enough performed
            let result := advance g rows prior B capacity fuel next.visited next.state (next.dart.1::kept)
              (x::sites) (raw+added) (cuts+next.cuts)
            obtain ⟨keptGood,keptAgree,scanMore,siteMore,rest⟩ :=
              ih next.visited next.state (next.dart.1::kept) (x::sites) (raw+added) (cuts+next.cuts) held agree
            change raw+added ≤ result.rawRows at scanMore
            change sites.length+1 ≤ result.sites.length at siteMore
            change advanceWork g rows prior B capacity fuel next.visited next.state + credit result.state ≤
              credit next.state + 31*(result.rawRows-(raw+added)) +
                (16*capacity+5)*(result.sites.length-(sites.length+1)) + 1 at rest
            simp only [advance,advanceWork,over,ite_false,cached,earlier,Bool.false_eq_true,performed]
            change Good result.state ∧ Agrees g result.state ∧ raw ≤ result.rawRows ∧ sites.length ≤ result.sites.length ∧
              1 + stepWork g rows capacity visited s + advanceWork g rows prior B capacity fuel next.visited next.state +
                credit result.state ≤ credit s + 31*(result.rawRows-raw) +
                  (16*capacity+5)*(result.sites.length-sites.length) + 1
            refine ⟨keptGood,keptAgree,by omega,by omega,?_⟩
            have count : result.sites.length - sites.length = result.sites.length - (sites.length+1) + 1 := by omega
            rw [count,Nat.mul_add]
            change stepWork g rows capacity visited s + credit next.state ≤ credit s + 31*added + (16*capacity+4) at paid
            omega

/-- The first row is offered before the bounded growth loop. -/
def oneGrowthWork (g : Graph n m W) (rows : Rows g) (B capacity : Nat)
    (prior visited : Vector Bool n) (s : State n m W) (seed : Site n) : Nat :=
  let now := put visited seed
  let scanned := scan g rows now s seed
  1 + (rows.row seed).length + feedWork g s (offers rows now seed) +
    advanceWork g rows prior B capacity n now scanned.1

theorem oneGrowth_amortized (g : Graph n m W) (rows : Rows g) (B capacity : Nat)
    (enough : bucketCapacity B ≤ capacity) (prior visited : Vector Bool n) (s : State n m W)
    (seed : Site n) (good : Good s) (agrees : Agrees g s) :
    let result := oneGrowth g rows B capacity prior visited s seed
    Good result.state ∧ Agrees g result.state ∧
      oneGrowthWork g rows B capacity prior visited s seed + credit result.state ≤
        credit s + 31*result.rawRows + (16*capacity+5)*(result.sites.length-1) + 2 := by
  let now := put visited seed
  let scanned := scan g rows now s seed
  let result := oneGrowth g rows B capacity prior visited s seed
  have goodAfter : Good scanned.1 := feed_good agrees good (offers rows now seed)
  have agreedAfter : Agrees g scanned.1 := HandledPrim.feed_agrees agrees (offers rows now seed)
  have first := scanner_bound rows now seed good agrees
  change feedWork g s (offers rows now seed) + credit scanned.1 ≤ _ at first
  obtain ⟨nextGood,nextAgree,bound,_,rest⟩ := advance_amortized g rows prior B capacity enough n now
    scanned.1 [] [seed] (rows.row seed).length scanned.2 goodAfter agreedAfter
  change (rows.row seed).length ≤ result.rawRows at bound
  change advanceWork g rows prior B capacity n now scanned.1 + credit result.state ≤ credit scanned.1 +
    31*(result.rawRows-(rows.row seed).length) + (16*capacity+5)*(result.sites.length-1) + 1 at rest
  refine ⟨nextGood,nextAgree,?_⟩
  change 1 + (rows.row seed).length + feedWork g s (offers rows now seed) +
    advanceWork g rows prior B capacity n now scanned.1 + credit result.state ≤
      credit s + 31*result.rawRows + (16*capacity+5)*(result.sites.length-1) + 2
  omega

open scoped BigOperators

private theorem credit_empty {s : State n m W} (agrees : Agrees g s) (untouched : s.touched = []) : credit s = 0 := by
  have dead (x : Site n) : s.queue.forest.live.get x = false := by
    apply Bool.eq_false_iff.mpr
    intro active
    have logged := agrees.logged x ((agrees.live x).mp active)
    simp [untouched] at logged
  change 7 * (∑ x : Site n, (if s.queue.forest.live.get x then
    (if (s.queue.forest.parent.get x).isNone then 1 else 0) +
      (if s.queue.forest.marked.get x then 2 else 0) else 0)) = 0
  simp [dead]

namespace Pass

open HandledPrimPass (Valid run finish handledQueue)

/-- Clearing writes nine cells for each logged installation. The three
paint scans update both visitation arrays and the representative map. -/
def finishWork (result : Growth n m W) : Nat :=
  9*result.state.touched.length + 3*result.sites.length + result.kept.length + 6

/-- Cost of the actual seeded pass, excluding its one-time allocation. -/
def runWork (g : Graph n m W) (rows : Rows g) (B capacity : Nat) :
    List (Site n) → HandledPrimPass.State n m W → Nat
  | [], _ => 0
  | seed::rest, s =>
    if s.earlier.get seed then 1 + runWork g rows B capacity rest s
    else
      let result := oneGrowth g rows B capacity s.earlier s.visited s.heap seed
      let work := 1 + oneGrowthWork g rows B capacity s.earlier s.visited s.heap seed
      match result.stop with
      | none => work
      | some stop => work + finishWork result + runWork g rows B capacity rest (finish s seed result stop)

private theorem run_amortized (g : Graph n m W) (rows : Rows g) (conn : TruncatedPrim.Connected g)
    (B capacity : Nat) (enough : bucketCapacity B ≤ capacity) (seeds : List (Site n))
    (s : HandledPrimPass.State n m W) (ref : TruncatedPrim.PassState g B)
    (valid : Valid g s ref) (good : Good s.heap) :
    let final := run g rows B capacity seeds s
    ∃ out : TruncatedPrim.PassState g B, Valid g final out ∧ ref.seen ⊆ out.seen ∧ s.scans ≤ final.scans ∧
      runWork g rows B capacity seeds s ≤ 40*(final.scans-s.scans) +
        (16*capacity+9)*(out.seen.card-ref.seen.card) + 9*seeds.length := by
  induction seeds generalizing s ref with
  | nil => exact ⟨ref,valid,fun _ h => h,Nat.le_refl _,by simp [runWork,run]⟩
  | cons seed rest ih =>
    by_cases prior : s.earlier.get seed = true
    · obtain ⟨out,checked,seen,monotone,cost⟩ := ih s ref valid good
      simp only [run,runWork,prior,ite_true,List.length_cons]
      refine ⟨out,checked,seen,monotone,?_⟩
      omega
    · let batch := oneGrowth g rows B capacity s.earlier s.visited s.heap seed
      have cert := HandledPrimGrowth.oneGrowth_certified g rows B capacity (handledQueue g rows capacity)
        s.earlier s.visited ref.seen valid.earlier valid.cleared s.heap good valid.agree valid.empty seed
        (prior ∘ (valid.earlier seed).mpr)
      have touched : batch.state.touched.length ≤ batch.rawRows := by
        simpa [batch,valid.clearedHeap] using HandledPrimGrowth.oneGrowth_touched
          g rows B capacity s.earlier s.visited s.heap seed
      obtain ⟨recipe,stopped,checkFinish⟩ := HandledPrimPass.finish_valid g conn valid seed cert touched
      obtain ⟨identified,_,kept,_,_,sites,_,_,_⟩ := cert
      let next := finish s seed batch recipe.stop
      let nextRef := TruncatedPrim.extend g conn ref seed recipe
      have scanNext : next.scans = s.scans + batch.rawRows := by cases recipe.stop <;> rfl
      have sitesNext : batch.sites.length ≤ recipe.members.card := by
        have count : batch.sites.length = identified.members.card :=
          (congrArg List.length sites).trans identified.charges.site_count
        rw [count]
        apply Finset.card_le_card
        intro v inside
        have atSite : v ∈ batch.sites := sites.symm ▸ (identified.charges.enumerates v).mpr inside
        have found : next.earlier.get v = true := by
          cases recipe.stop <;> simp [next,finish,HandledPrimPass.paintBit_read,atSite]
        rcases Finset.mem_union.mp ((checkFinish.earlier v).mp found) with new | before
        · exact new
        · exact (Finset.disjoint_left.mp identified.separate inside before).elim
      have edgeCount : batch.kept.length ≤ batch.sites.length := by
        rw [kept,sites,identified.charges.site_count]
        exact identified.pulls
      obtain ⟨stillGood,stillAgrees,paid⟩ := oneGrowth_amortized g rows B capacity enough
        s.earlier s.visited s.heap seed good valid.agree
      have creditOld := credit_empty valid.agree valid.clearedHeap
      change oneGrowthWork g rows B capacity s.earlier s.visited s.heap seed + credit batch.state ≤
        credit s.heap + 31*batch.rawRows + (16*capacity+5)*(batch.sites.length-1) + 2 at paid
      rw [creditOld] at paid
      have nextGood : Good next.heap := by
        cases recipe.stop <;> exact HandledPrimInvariant.clear_good stillAgrees stillGood
      have siteWork := Nat.mul_le_mul_left (16*capacity+5) (Nat.sub_le batch.sites.length 1)
      have unitSplit : (16*capacity+9)*batch.sites.length =
          (16*capacity+5)*batch.sites.length + 4*batch.sites.length := by
        rw [show 16*capacity+9 = (16*capacity+5)+4 by omega,Nat.add_mul]
      have thisPaid : 1 + oneGrowthWork g rows B capacity s.earlier s.visited s.heap seed + finishWork batch ≤
          40*batch.rawRows + (16*capacity+9)*batch.sites.length + 9 := by
        rw [unitSplit]
        unfold finishWork
        omega
      obtain ⟨out,checked,seen,monotone,later⟩ := ih next nextRef checkFinish nextGood
      have runEq : run g rows B capacity (seed::rest) s = run g rows B capacity rest next := by
        simp only [run,ite_eq_right prior,batch,stopped,next]
      have workEq : runWork g rows B capacity (seed::rest) s =
          1 + oneGrowthWork g rows B capacity s.earlier s.visited s.heap seed + finishWork batch +
            runWork g rows B capacity rest next := by
        simp only [runWork,ite_eq_right prior,batch,stopped,next]
      rw [runEq,workEq,List.length_cons]
      have nondecreasing : s.scans ≤ (run g rows B capacity rest next).scans := by omega
      refine ⟨out,checked,fun v hv => seen (Finset.mem_union_right _ hv),nondecreasing,?_⟩
      have seenCount : nextRef.seen.card = recipe.members.card+ref.seen.card :=
        Finset.card_union_of_disjoint recipe.separate
      have futureCount := Finset.card_le_card seen
      have scanSplit : (run g rows B capacity rest next).scans-s.scans =
          batch.rawRows+((run g rows B capacity rest next).scans-next.scans) := by omega
      have seenSplit : out.seen.card-ref.seen.card = recipe.members.card+(out.seen.card-nextRef.seen.card) := by omega
      rw [scanSplit,seenSplit,Nat.mul_add 40,Nat.mul_add (16*capacity+9)]
      have enoughSites := Nat.mul_le_mul_left (16*capacity+9) sitesNext
      omega

/-- Twelve dense arrays are allocated once. Each subsequent growth reuses
them and clears only the handles it actually touched. -/
def passWork (g : Graph n m W) (rows : Rows g) (B : Nat) : Nat :=
  12*n + runWork g rows B (bucketCapacity B) (List.finRange n) HandledPrimPass.start

theorem pass_amortized (g : Graph n m W) (rows : Rows g) (conn : TruncatedPrim.Connected g) (B : Nat) :
    passWork g rows B ≤ 80*m + (16*bucketCapacity B+30)*n := by
  obtain ⟨out,_,_,_,cost⟩ := run_amortized g rows conn B (bucketCapacity B) (le_refl _)
    (List.finRange n) HandledPrimPass.start (TruncatedPrim.start g B) (HandledPrimPass.start_valid g B)
    (HandledPrimInvariant.blank_good n m W)
  have scans := (HandledPrimPass.checked_row_work g rows conn B).1
  change (run g rows B (bucketCapacity B) (List.finRange n) HandledPrimPass.start).scans = 2*m at scans
  have sites : out.seen.card ≤ n := by simpa using Finset.card_le_univ out.seen
  have bound := Nat.mul_le_mul_left (16*bucketCapacity B+9) sites
  change runWork g rows B (bucketCapacity B) (List.finRange n) HandledPrimPass.start ≤
    40*((run g rows B (bucketCapacity B) (List.finRange n) HandledPrimPass.start).scans-0) +
      (16*bucketCapacity B+9)*(out.seen.card-0) + 9*(List.finRange n).length at cost
  rw [scans,Nat.sub_zero,Nat.sub_zero,List.length_finRange] at cost
  unfold passWork
  rw [show 16*bucketCapacity B+30 = (16*bucketCapacity B+9)+21 by omega,Nat.add_mul]
  omega

end Pass

end UndirectedSSSP.HandledPrimCost

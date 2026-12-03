import HandledPrimGrowth
import HandledPrimInvariant

/-! The seeded pass reuses its frontier and two dense bit arrays. Its
execution uses only list and vector operations. The Finset cut accounting
appears in propositions used to certify the resulting pass. -/

namespace UndirectedSSSP.HandledPrimPass

open TruncatedPrim (Site Graph Rows Finish Connected PassState)
open HandledPrimGrowth (Growth QueueInvariant)

variable {n m : Nat} {W : Type*} [LinearOrder W]

structure State (n m : Nat) (W : Type*) where
  earlier : Vector Bool n
  visited : Vector Bool n
  heap : HandledPrim.State n m W
  labels : Vector (Site n) n
  representatives : List (Site n)
  edges : List (Fin m)
  scans : Nat
  clears : Nat
  cuts : Nat

def start : State n m W :=
  ⟨Vector.replicate n false,Vector.replicate n false,HandledPrim.blank n m W,
    Vector.ofFn id,[],[],0,0,0⟩

def paintBit (bits : Vector Bool n) (value : Bool) : List (Site n) → Vector Bool n
  | [] => bits
  | x::xs => paintBit (bits.set x.val value x.isLt) value xs

theorem paintBit_read (bits : Vector Bool n) (value : Bool) (xs : List (Site n)) (v : Site n) :
    (paintBit bits value xs).get v = if v∈xs then value else bits.get v := by
  induction xs generalizing bits with
  | nil => simp [paintBit]
  | cons x xs ih =>
    rw [paintBit,ih]
    by_cases same : v = x
    · subst x
      rw [ite_eq_left List.mem_cons_self]
      by_cases known : v∈xs
      · simp [known]
      · rw [ite_eq_right known]
        exact Vector.getElem_set_self v.isLt
    · have different : x.val ≠ v.val := fun eq => same (Fin.ext eq.symm)
      by_cases known : v∈xs
      · simp [known]
      · rw [ite_eq_right known,ite_eq_right (fun h => (List.mem_cons.mp h).elim same known)]
        exact Vector.getElem_set_ne x.isLt v.isLt different

def finish (s : State n m W) (seed : Site n) (growth : Growth n m W) (stop : Finish n) : State n m W :=
  let (name,reps) := match stop with
    | .attached v => (s.labels.get v,s.representatives)
    | _ => (seed,seed::s.representatives)
  ⟨paintBit s.earlier true growth.sites,paintBit growth.visited false growth.sites,
    HandledPrim.clear growth.state,TruncatedPrim.paint s.labels name growth.sites,reps,
    growth.kept++s.edges,s.scans+growth.rawRows,s.clears+growth.state.touched.length,s.cuts+growth.cuts⟩

def run (g : Graph n m W) (rows : Rows g) (B capacity : Nat) :
    List (Site n) → State n m W → State n m W
  | [],s => s
  | v::vs,s =>
    if s.earlier.get v then run g rows B capacity vs s
    else
      let growth := HandledPrimGrowth.oneGrowth g rows B capacity s.earlier s.visited s.heap v
      match growth.stop with
      | none => s
      | some stop => run g rows B capacity vs (finish s v growth stop)

structure Valid (g : Graph n m W) {B : Nat} (s : State n m W) (ref : PassState g B) : Prop where
  earlier : ∀ v, s.earlier.get v = true ↔ v ∈ ref.seen
  cleared : ∀ v, s.visited.get v = false
  agree : HandledPrim.Agrees g s.heap
  empty : TruncatedPrim.Represents g (TruncatedPrim.eligible g ∅) s.heap.darts
  names : s.labels = ref.labels.map
  roots : s.representatives.toFinset = ref.roots
  unique : s.representatives.Nodup
  edges : s.edges = ref.edges
  scans : s.scans = ref.scans
  clearedHeap : s.heap.touched = []
  clearBound : s.clears ≤ s.scans

theorem start_valid (g : Graph n m W) (B : Nat) : Valid g (start (n := n) (m := m) (W := W))
    (TruncatedPrim.start g B) := by
  refine ⟨?_,?_,HandledPrim.blank_agrees g,TruncatedPrim.empty_cut g,rfl,rfl,by simp [start],rfl,rfl,rfl,Nat.le_refl 0⟩
  · simp [start,TruncatedPrim.start,Vector.get]
  · simp [start,Vector.get]

theorem finish_valid (g : Graph n m W) (connected : Connected g) {B capacity : Nat} {rows : Rows g}
    {invariant : QueueInvariant g rows capacity} {s : State n m W} {ref : PassState g B}
    (valid : Valid g s ref) (seed : Site n) {growth : Growth n m W}
    (cert : HandledPrimGrowth.Certified g ref.seen B seed capacity invariant growth)
    (touched : growth.state.touched.length ≤ growth.rawRows) :
    ∃ batch : TruncatedPrim.Growth g ref.seen B seed,
      growth.stop = some batch.stop ∧ Valid g (finish s seed growth batch.stop)
        (TruncatedPrim.extend g connected ref seed batch) := by
  obtain ⟨batch,stopped,kept,_,scanned,sites,visited,_,agrees⟩ := cert
  let stop := batch.stop
  have facts (v : Site n) : v∈growth.sites ↔ v∈batch.members := sites ▸ batch.charges.enumerates v
  have fresh : seed ∉ s.representatives := by
    intro mem
    have root : seed ∈ ref.roots := valid.roots ▸ List.mem_toFinset.mpr mem
    exact Finset.disjoint_left.mp batch.separate batch.seed_mem (ref.roots_inside root)
  have prior (v : Site n) : (paintBit s.earlier true growth.sites).get v = true ↔ v∈batch.members∪ref.seen := by
    rw [paintBit_read]
    by_cases mem : v∈growth.sites
    · simp [mem,(facts v).mp mem]
    · simp [mem,valid.earlier,show v∉batch.members from mem ∘ (facts v).mpr]
  have cleared (v : Site n) : (paintBit growth.visited false growth.sites).get v = false := by
    rw [paintBit_read]
    by_cases mem : v∈growth.sites
    · simp [mem]
    · simpa [mem] using Bool.eq_false_iff.mpr (fun yes => mem ((facts v).mpr ((visited v).mp yes)))
  have nameMatch : (finish s seed growth stop).labels = (TruncatedPrim.extend g connected ref seed batch).labels.map := by
    change (finish s seed growth stop).labels = (TruncatedPrim.nextLabels g ref seed batch).map
    rw [show (TruncatedPrim.nextLabels g ref seed batch).map =
      TruncatedPrim.paint ref.labels.map (match batch.stop with
        | .attached v => ref.labels.map.get v
        | _ => seed) batch.charges.vertices from rfl]
    change _ = TruncatedPrim.paint _ (match stop with | .attached v => _ | _ => _) _
    cases stop <;> simp [finish,sites,valid.names]
  have roots : (finish s seed growth stop).representatives.toFinset =
      (TruncatedPrim.extend g connected ref seed batch).roots := by
    change _ = TruncatedPrim.nextRoots ref.roots seed stop
    cases stop <;> simp [finish,TruncatedPrim.nextRoots,valid.roots]
  have unique : (finish s seed growth stop).representatives.Nodup := by
    cases stop <;> simp [finish,valid.unique,fresh]
  refine ⟨batch,stopped,?_,?_,?_,?_,nameMatch,roots,unique,?_,?_,?_,?_⟩
  · intro v
    cases reason : stop <;> exact prior v
  · intro v
    cases reason : stop <;> exact cleared v
  · cases reason : stop <;> exact HandledPrim.clear_agrees agrees
  · cases reason : stop <;> exact HandledPrim.clear_cut agrees
  · cases stop <;> simp [finish,kept,valid.edges,TruncatedPrim.extend]
  · cases stop <;> simp [finish,scanned,valid.scans,TruncatedPrim.extend,Nat.add_comm]
  · cases stop <;> rfl
  · have counted := Nat.add_le_add valid.clearBound touched
    cases stop <;> exact counted

theorem run_valid (g : Graph n m W) (rows : Rows g) (conn : Connected g) (B capacity : Nat)
    (invariant : QueueInvariant g rows capacity)
    (clear : ∀ s, invariant.held s → HandledPrim.Agrees g s → invariant.held (HandledPrim.clear s))
    (seeds : List (Site n)) (s : State n m W) (ref : PassState g B)
    (valid : Valid g s ref) (held : invariant.held s.heap) :
    ∃ result : PassState g B, Valid g (run g rows B capacity seeds s) result ∧
      ref.seen ⊆ result.seen ∧ ∀ v ∈ seeds, v ∈ result.seen := by
  induction seeds generalizing s ref with
  | nil => exact ⟨ref,valid,fun _ h => h,by simp⟩
  | cons v vs ih =>
    have test := valid.earlier v
    by_cases prior : s.earlier.get v = true
    · obtain ⟨r,good,old,rest⟩ := ih s ref valid held
      refine ⟨r,by simpa [run,prior] using good,old,?_⟩
      intro x mem
      rcases List.mem_cons.mp mem with rfl | more
      · exact old (test.mp prior)
      · exact rest x more
    · let batch := HandledPrimGrowth.oneGrowth g rows B capacity s.earlier s.visited s.heap v
      have proof : HandledPrimGrowth.Certified g ref.seen B v capacity invariant batch :=
        HandledPrimGrowth.oneGrowth_certified g rows B capacity invariant s.earlier s.visited
          ref.seen valid.earlier valid.cleared s.heap held valid.agree valid.empty v (prior ∘ test.mpr)
      have touched : batch.state.touched.length ≤ batch.rawRows := by
        simpa [batch,valid.clearedHeap] using HandledPrimGrowth.oneGrowth_touched
          g rows B capacity s.earlier s.visited s.heap v
      obtain ⟨recipe,stopped,finished⟩ := finish_valid g conn valid v proof touched
      have batchHeld := clear batch.state proof.choose_spec.2.2.2.2.2.2.1 proof.choose_spec.2.2.2.2.2.2.2
      have finishedHeld : invariant.held (finish s v batch recipe.stop).heap := by
        cases stopped : recipe.stop <;> exact batchHeld
      obtain ⟨r,good,old,rest⟩ := ih _ _ finished finishedHeld
      refine ⟨r,?_,fun x hx => old (Finset.mem_union_right _ hx),?_⟩
      · simpa [run,prior,← show batch = HandledPrimGrowth.oneGrowth g rows B capacity s.earlier s.visited s.heap v from rfl,stopped] using good
      · intro x mem
        rcases List.mem_cons.mp mem with rfl | more
        · exact old (Finset.mem_union_left _ recipe.seed_mem)
        · exact rest x more

def pass (g : Graph n m W) (rows : Rows g) (B capacity : Nat) : State n m W :=
  run g rows B capacity (List.finRange n) start

theorem pass_valid (g : Graph n m W) (rows : Rows g) (conn : Connected g) (B capacity : Nat)
    (invariant : QueueInvariant g rows capacity)
    (clear : ∀ s, invariant.held s → HandledPrim.Agrees g s → invariant.held (HandledPrim.clear s))
    (blank : invariant.held (HandledPrim.blank n m W)) :
    ∃ result : PassState g B,
      Valid g (pass g rows B capacity) result ∧ result.seen = Finset.univ := by
  obtain ⟨result,valid,_,seen⟩ := run_valid g rows conn B capacity invariant clear (List.finRange n)
    start (TruncatedPrim.start g B) (start_valid g B) blank
  exact ⟨result,valid,Finset.eq_univ_iff_forall.mpr (fun v => seen v (by simp))⟩


def handledQueue (g : Graph n m W) (rows : Rows g) (capacity : Nat) :
    QueueInvariant g rows capacity where
  held := HandledPrimInvariant.Good
  ready := fun _ good => good.ready
  feed := fun _ darts good agree => HandledPrimInvariant.feed_good agree good darts
  next := by
    intro visited state result good agrees ran
    cases found : HandledPrim.pull state capacity with
    | none => simp [HandledPrimGrowth.step,found] at ran
    | some entry =>
      obtain ⟨dart,next⟩ := entry
      have prepared := HandledPrimInvariant.pull_good good capacity dart found
      have agreed := HandledPrim.pull_agrees agrees good.ready capacity dart found
      rw [HandledPrimGrowth.step,found] at ran
      let updated := HandledPrimGrowth.put visited (TruncatedPrim.head g dart)
      let scanned := HandledPrimGrowth.scan g rows updated next (TruncatedPrim.head g dart)
      have eq : (⟨dart,updated,scanned.1,scanned.2⟩ : HandledPrimGrowth.Step n m W) = result :=
        Option.some.inj ran
      rw [← eq]
      exact HandledPrimInvariant.feed_good agreed prepared _

/-- Use only the maintained handled-heap state, with bucket capacity
computed from the limit on the live cut. -/
theorem checked_pass (g : Graph n m W) (rows : Rows g) (conn : Connected g) (B : Nat) :
    ∃ result : PassState g B,
      Valid g (pass g rows B (HeapDegreeHistory.bucketCapacity B)) result ∧
      result.seen = Finset.univ :=
  pass_valid g rows conn B _ (handledQueue g rows _) (fun _ good agrees =>
    HandledPrimInvariant.clear_good agrees good) (HandledPrimInvariant.blank_good n m W)


/-- The full pass scans both numbered incidences of every input edge.
One reset is charged per entry of the actual touched-handle log. -/
theorem checked_row_work (g : Graph n m W) (rows : Rows g) (conn : Connected g) (B : Nat) :
    let result := pass g rows B (HeapDegreeHistory.bucketCapacity B)
    result.scans = 2*m ∧ result.clears ≤ 2*m := by
  obtain ⟨ref,valid,seen⟩ := checked_pass g rows conn B
  have counts := valid.scans.trans (ref.read_count.trans (seen ▸ TruncatedPrim.all_incidences g))
  exact ⟨counts,valid.clearBound.trans_eq counts⟩

end UndirectedSSSP.HandledPrimPass

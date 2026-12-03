import HeapDegreeHistory

/-! Measured extraction costs for the handled linking heap. Collision
counts come from the actual consolidation; the pointer potential pays the
large root scan. -/

namespace UndirectedSSSP.HeapDeleteCost

open Finset
open scoped BigOperators
open HandledHeap
open HeapConsolidation
open HeapDeleteMin (Ready plan inputs afterPromotion promote removeRoot remainingKeys finish)
open HeapDegreeHistory (Certified bucketCapacity)

variable {n b : Nat} {W : Type*} [LinearOrder W]

private def credit (h : Forest n) (x : Site n) : Nat :=
  if h.live.get x then (if (h.parent.get x).isNone then 1 else 0) + (if h.marked.get x then 2 else 0) else 0

private theorem remove_credit (h : Forest n) (x : Site n) (root : Root h x) :
    potential (removeRoot h x) + 1 + (if h.marked.get x then 2 else 0) = potential h := by
  let reduced := removeRoot h x
  have rest : (∑ y ∈ (univ : Finset (Site n)).erase x, credit reduced y) =
      ∑ y ∈ (univ : Finset (Site n)).erase x, credit h y := by
    apply Finset.sum_congr rfl
    intro y here
    have different := (Finset.mem_erase.mp here).1
    simp [credit,reduced,removeRoot,different]
  have before : credit h x = 1 + (if h.marked.get x then 2 else 0) := by
    simp [credit,root.1,root.2]
  have after : credit reduced x = 0 := by simp [credit,reduced,removeRoot]
  change (∑ y, credit reduced y) + 1 + _ = ∑ y, credit h y
  rw [← Finset.sum_erase_add univ (credit reduced) (Finset.mem_univ x),
    ← Finset.sum_erase_add univ (credit h) (Finset.mem_univ x),rest,before,after]
  omega

private theorem promote_credit (h : Forest n) (x : Site n) (sites : List (Site n))
    (unique : sites.Nodup) (ready : ∀ y∈sites, h.live.get y = true ∧ h.parent.get y = some x) :
    potential (promote h x sites) ≤ potential h + sites.length := by
  induction sites generalizing h with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp unique
    obtain ⟨live,parent⟩ := ready y (by simp)
    have tail : ∀ z∈ys, (cut h y x).live.get z = true ∧ (cut h y x).parent.get z = some x := by
      intro z mem
      have different : z ≠ y := fun eq => fresh (eq ▸ mem)
      obtain ⟨active,edge⟩ := ready z (List.mem_cons_of_mem y mem)
      exact ⟨active,by simpa only [cut_parent,ite_eq_right different] using edge⟩
    have before := cut_credit h y x live parent
    have after := ih (cut h y x) distinct tail
    simp only [promote,List.length_cons]
    omega

theorem promotion_credit {q : Queue n W} {x : Site n} (r : Ready q x) :
    potential (afterPromotion q.forest x) + 1 ≤ potential q.forest + (readChildren q.forest x).length := by
  have removed := remove_credit q.forest x r.root
  have moved := promote_credit (removeRoot q.forest x) x (readChildren q.forest x) r.childUnique (by
    intro y member
    have old := (r.childRow y).mp member
    have different : y ≠ x := by
      intro eq
      subst y
      have noParent := r.root.2
      rw [noParent] at old
      simp at old
    exact ⟨by simpa [removeRoot,different] using old.1,old.2⟩)
  change potential (afterPromotion q.forest x) ≤ _ at moved
  omega

theorem place_credit (keys : Vector (Option W) n) (s : State n b) (x : Site n) (fuel : Nat)
    (valid : ValidBuckets s) (root : Root s.forest x) (fresh : ¬ Present s.buckets x) :
    (place keys s x fuel).links + potential (place keys s x fuel).state.forest ≤ potential s.forest := by
  induction fuel generalizing s x with
  | zero => simp [place]
  | succ fuel ih =>
    by_cases fits : s.forest.degree.get x < b
    · let i : Fin b := ⟨s.forest.degree.get x,fits⟩
      cases row : s.buckets.get i with
      | none => simp [place,fits,show (⟨s.forest.degree.get x,fits⟩ : Fin b) = i from rfl,row]
      | some y =>
        let both := pair keys x y
        let next : State n b := ⟨linkRoots s.forest both.2 both.1,slot s.buckets i none⟩
        have loser : Root s.forest both.2 := by
          have other := (valid i y row).1
          unfold both pair
          split
          · split <;> assumption
          · exact other
          · exact root
        have prepared := place_roots keys s x 1 valid root fresh
        have stage : ValidBuckets next ∧ Root next.forest both.1 ∧ ¬ Present next.buckets both.1 := by
          simpa [place,fits,show (⟨s.forest.degree.get x,fits⟩ : Fin b) = i from rfl,row,next,both] using prepared
        have paid := linkRoots_credit s.forest both.2 both.1 loser.1 loser.2
        have rest := ih next both.1 stage.1 stage.2.1 stage.2.2
        change (place keys next both.1 fuel).links + potential (place keys next both.1 fuel).state.forest ≤
          potential (linkRoots s.forest both.2 both.1) at rest
        simp only [place,dite_eq_left fits,show (⟨s.forest.degree.get x,fits⟩ : Fin b) = i from rfl,row]
        change (place keys next both.1 fuel).links + 1 + potential (place keys next both.1 fuel).state.forest ≤
          potential s.forest
        omega
    · simp [place,fits]

theorem collect_credit (keys : Vector (Option W) n) (s : State n b) (roots : List (Site n))
    (valid : ValidBuckets s) (unique : roots.Nodup)
    (ready : ∀ x∈roots, Root s.forest x ∧ ¬ Present s.buckets x) :
    (collect keys s roots).links + potential (collect keys s roots).state.forest ≤ potential s.forest := by
  induction roots generalizing s with
  | nil => simp [collect]
  | cons x xs ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp unique
    obtain ⟨isRoot,unused⟩ := ready x (by simp)
    let first := place keys s x (b+1)
    have buckets := (place_roots keys s x (b+1) valid isRoot unused).1
    have tail : ∀ y∈xs, Root first.state.forest y ∧ ¬ Present first.state.buckets y := by
      intro y mem
      have other : y ≠ x := fun eq => fresh (eq ▸ mem)
      obtain ⟨old,absent⟩ := ready y (List.mem_cons_of_mem x mem)
      have saved := place_untouched keys s x y (b+1) other absent
      refine ⟨⟨saved.1.trans old.1,saved.2.trans old.2⟩,?_⟩
      intro found
      exact (place_origin keys s x y (b+1) (.inr found)).elim other absent
    have firstPaid := place_credit keys s x (b+1) valid isRoot unused
    have paid := ih first.state buckets distinct tail
    change first.links + (collect keys first.state xs).links + potential (collect keys first.state xs).state.forest ≤ _
    change first.links + potential first.state.forest ≤ _ at firstPaid
    omega

/-- One unit of potential pays for each actual link. Promotion can create
one root per reported child, and removing the selected root returns a unit. -/
theorem plan_credit {q : Queue n W} {x : Site n} (r : Ready q x) (capacity : Nat) :
    (plan q x capacity).links + potential (finish q x capacity).forest + 1 ≤
      potential q.forest + (readChildren q.forest x).length := by
  let state : State n capacity := ⟨afterPromotion q.forest x,Vector.replicate capacity none⟩
  have empty : ValidBuckets state := by
    intro i y row
    simp [state,Vector.get] at row
  have roots : ∀ y∈inputs q.forest x, Root state.forest y ∧ ¬ Present state.buckets y := by
    intro y mem
    refine ⟨(HeapDeleteMin.input_iff r y).mp mem,?_⟩
    rintro ⟨i,row⟩
    simp [state,Vector.get] at row
  have consolidation := collect_credit (remainingKeys q x) state (inputs q.forest x) empty (HeapDeleteMin.inputs_unique r) roots
  change (plan q x capacity).links + potential (finish q x capacity).forest ≤
    potential (afterPromotion q.forest x) at consolidation
  have paid := promotion_credit r
  omega

private def pairComparisons (keys : Vector (Option W) n) (x y : Site n) : Nat :=
  if (keys.get x).isSome && (keys.get y).isSome then 1 else 0

omit [LinearOrder W] in
private theorem pairComparisons_le (keys : Vector (Option W) n) (x y : Site n) :
    pairComparisons keys x y ≤ 1 := by
  unfold pairComparisons
  split <;> omega

structure Probes where
  buckets : Nat
  comparisons : Nat

/-- Count occupied and empty bucket reads along the actual placement
chain. A capacity guard or exhausted fuel performs no indexed read. -/
def placeProbes (keys : Vector (Option W) n) (s : State n b) (x : Site n) : Nat → Probes
  | 0 => ⟨0,0⟩
  | fuel+1 =>
    let d := s.forest.degree.get x
    if fits : d < b then
      let i : Fin b := ⟨d,fits⟩
      match s.buckets.get i with
      | none => ⟨1,0⟩
      | some y =>
        let both := pair keys x y
        let next : State n b := ⟨linkRoots s.forest both.2 both.1,slot s.buckets i none⟩
        let tail := placeProbes keys next both.1 fuel
        ⟨tail.buckets+1,tail.comparisons+pairComparisons keys x y⟩
    else ⟨0,0⟩

theorem placeProbes_le (keys : Vector (Option W) n) (s : State n b) (x : Site n) (fuel : Nat) :
    (placeProbes keys s x fuel).buckets ≤ (place keys s x fuel).links + 1 ∧
      (placeProbes keys s x fuel).comparisons ≤ (place keys s x fuel).links := by
  induction fuel generalizing s x with
  | zero => simp [placeProbes,place]
  | succ fuel ih =>
    by_cases fits : s.forest.degree.get x < b
    · let i : Fin b := ⟨s.forest.degree.get x,fits⟩
      cases entry : s.buckets.get i with
      | none => simp [placeProbes,place,fits,show (⟨s.forest.degree.get x,fits⟩ : Fin b) = i from rfl,entry]
      | some y =>
        let both := pair keys x y
        let next : State n b := ⟨linkRoots s.forest both.2 both.1,slot s.buckets i none⟩
        have measures := ih next both.1
        have compare := pairComparisons_le keys x y
        simp only [placeProbes,place,dite_eq_left fits,show (⟨s.forest.degree.get x,fits⟩ : Fin b) = i from rfl,entry]
        change (placeProbes keys next both.1 fuel).buckets + 1 ≤ (place keys next both.1 fuel).links + 1 + 1 ∧
          (placeProbes keys next both.1 fuel).comparisons + pairComparisons keys x y ≤
            (place keys next both.1 fuel).links + 1
        exact ⟨by omega,by omega⟩
    · simp [placeProbes,place,fits]

def collectProbes (keys : Vector (Option W) n) (s : State n b) : List (Site n) → Probes
  | [] => ⟨0,0⟩
  | x::xs =>
    let now := placeProbes keys s x (b+1)
    let after := collectProbes keys (place keys s x (b+1)).state xs
    ⟨now.buckets+after.buckets,now.comparisons+after.comparisons⟩

theorem collectProbes_le (keys : Vector (Option W) n) (s : State n b) (roots : List (Site n)) :
    (collectProbes keys s roots).buckets ≤ (collect keys s roots).links + roots.length ∧
      (collectProbes keys s roots).comparisons ≤ (collect keys s roots).links := by
  induction roots generalizing s with
  | nil => simp [collect,collectProbes]
  | cons x xs ih =>
    have here := placeProbes_le keys s x (b+1)
    have rest := ih (place keys s x (b+1)).state
    simp only [collect,collectProbes,List.length_cons]
    exact ⟨by omega,by omega⟩

private def bestComparisons (keys : Vector (Option W) n) : List (Site n) → Nat
  | [] => 0
  | x::xs => bestComparisons keys xs + ((best keys xs).map (pairComparisons keys x)).getD 0

private theorem bestComparisons_le (keys : Vector (Option W) n) (sites : List (Site n)) :
    bestComparisons keys sites ≤ sites.length := by
  induction sites with
  | nil => rfl
  | cons x xs ih =>
    cases chosen : best keys xs with
    | none => simp [bestComparisons,chosen]; omega
    | some y =>
      have one := pairComparisons_le keys x y
      simp [bestComparisons,chosen]
      omega

private def planProbes (q : Queue n W) (x : Site n) (capacity : Nat) : Probes :=
  collectProbes (remainingKeys q x) ⟨afterPromotion q.forest x,Vector.replicate capacity none⟩ (inputs q.forest x)

private theorem planProbes_le (q : Queue n W) (x : Site n) (capacity : Nat) :
    (planProbes q x capacity).buckets ≤ (plan q x capacity).links + (inputs q.forest x).length ∧
      (planProbes q x capacity).comparisons ≤ (plan q x capacity).links :=
  collectProbes_le (remainingKeys q x) ⟨afterPromotion q.forest x,Vector.replicate capacity none⟩ (inputs q.forest x)

/-- Charge the removal, root read and filter, child read and promotion,
root dispatch, actual bucket probes and merges, weight comparisons, and
the allocation and final scan of the degree slots. Each splice counts as
one constant-size operation. -/
def actualDeleteWork (q : Queue n W) (x : Site n) (capacity : Nat) : Nat :=
  let moves := (readChildren q.forest x).length
  let roots := (readRow q.forest q.forest.firstRoot n).length
  let probes := planProbes q x capacity
  let result := plan q x capacity
  1 + 2*roots + 2*moves + (inputs q.forest x).length + probes.buckets + result.links +
    probes.comparisons + bestComparisons (remainingKeys q x) result.candidates + 2*capacity

/-- Enough credit for both pointer and comparison work charged by a link. -/
def workPotential (h : Forest n) : Nat := 7 * potential h

theorem scale_credit {before after : Forest n} {work budget : Nat}
    (paid : work + potential after ≤ potential before + budget) :
    work + workPotential after ≤ workPotential before + 7*budget := by
  unfold workPotential
  omega

theorem actualDeleteWork_amortized {q : Queue n W} {x : Site n} (r : Ready q x)
    (cert : Certified q.forest) (capacity : Nat) {B : Nat} (bounded : (liveSet q.forest).card ≤ B)
    (enough : bucketCapacity B ≤ capacity) :
    actualDeleteWork q x capacity + workPotential (finish q x capacity).forest ≤
      workPotential q.forest + 16*capacity + 3 := by
  let links := (plan q x capacity).links
  let scans := (inputs q.forest x).length
  let children := (readChildren q.forest x).length
  have noExtras := cert.plan_no_extra_of_live_le x capacity r.root r.parents r.ordered r.keyLive bounded enough
  have slots : occupied (plan q x capacity).state.buckets ≤ capacity := occupied_le _
  have filled : links + occupied (plan q x capacity).state.buckets = scans := by
    simpa [noExtras,links,scans] using HeapDeleteMin.plan_links q x capacity
  have candidates : (plan q x capacity).candidates.length ≤ capacity := by
    rw [Batch.candidates,noExtras,List.nil_append]
    simpa using List.length_filterMap_le id (plan q x capacity).state.buckets.toList
  have comparisons := (bestComparisons_le (remainingKeys q x) (plan q x capacity).candidates).trans candidates
  have probes := planProbes_le q x capacity
  have roots : (readRow q.forest q.forest.firstRoot n).length ≤ scans + 1 := by
    have count := HeapDeleteMin.input_count r
    change scans = _ at count
    omega
  have degree : children ≤ capacity := r.childDegree.trans_le
    (Nat.le_of_lt ((cert.degree_lt_capacity_of_live_le x r.root.1 bounded).trans_le enough))
  have paid := plan_credit r capacity
  unfold actualDeleteWork workPotential
  change 1 + 2 * (readRow q.forest q.forest.firstRoot n).length + 2 * children + scans +
    (planProbes q x capacity).buckets + links + (planProbes q x capacity).comparisons +
    bestComparisons (remainingKeys q x) (plan q x capacity).candidates + 2 * capacity +
    7 * potential (finish q x capacity).forest ≤ 7 * potential q.forest + 16 * capacity + 3
  omega

end UndirectedSSSP.HeapDeleteCost

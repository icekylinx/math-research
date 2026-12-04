import NativeMemoryTargets

/-! Build one shared virtual view per actually occupied body/root pair.
All roles at the same pair read that view. The root's DFS position
provides the old source for every returned physical placement. -/

noncomputable section
set_option maxHeartbeats 1200000
namespace UndirectedSSSP.NativeMemoryPlan
open NativeCappedForest (ClockTree)
open NativeCopiedRows (Copy)
open NativeRoles (Table)
open NativeMemoryTargets (Target direction budget target rows byBody byRoot)
open NativeVirtualTree (View)
open BarrierOrder (HeightOrdered)
open OrderedCuts (Location)
open MarkTree (Site)
open BodyRootVolume (Run)
open SSSP.OrderedGrouping.Costs (sort sort_correct)
variable {n b c k count : Nat} {trees : Nat → ClockTree}

structure Root (trees : Nat → ClockTree) where
  index : Nat
  view : Option (View (trees index))

def atRoot : List (Root trees) → (r : Nat) → Option (View (trees r))
  | [],_ => none
  | x::xs,r => if same : x.index=r then same ▸ x.view else atRoot xs r

private theorem atRoot_mem (xs : List (Root trees)) (sorted : xs.Pairwise (fun a b => a.index<b.index))
    (g : Root trees) (present : g∈xs) : atRoot xs g.index=g.view := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp sorted
    rcases List.mem_cons.mp present with same | tail
    · subst x; simp [atRoot]
    · have ne : x.index≠g.index := (head _ tail).ne
      simp [atRoot,ne,ih rest tail]

def group (whereAt : Copy n k → Location trees) (g : Run (Copy n k)) : Root trees :=
  ⟨(whereAt g.first).tree,NativeVirtualTree.build _ ((rows whereAt g).map Prod.snd)⟩

def roots (whereAt : Copy n k → Location trees) (xs : List (Copy n k)) : List (Root trees) :=
  (byRoot whereAt xs).1.map (group whereAt)

private theorem ordered_roots (whereAt : Copy n k → Location trees) (xs : List (Copy n k)) :
    (roots whereAt xs).Pairwise (fun a b => a.index<b.index) := by
  rw [roots,List.pairwise_map]
  apply BodyRootVolume.run_separation (fun a => (whereAt a).tree)
  let prior (a b : Copy n k) := decide ((whereAt a).tree≤(whereAt b).tree)
  have trans (a b c : Copy n k) (ab : prior a b=true) (bc : prior b c=true) : prior a c=true :=
    decide_eq_true ((of_decide_eq_true ab).trans (of_decide_eq_true bc))
  have total (a b : Copy n k) : (prior a b || prior b a)=true := by simp [prior,le_total]
  rw [sort_correct]
  exact (List.pairwise_mergeSort trans total xs).imp fun paid => of_decide_eq_true paid

/-- The body index has one entry per body. Its inner lists contain one
nonempty entry per occupied root, shared by all readers in that pair. -/
def bank (data : Table n b) (whereAt : Copy n k → Location trees) (xs : List (Copy n k)) :
    Vector (List (Root trees)) b := (byBody data xs).map (roots whereAt)

theorem selects (data : Table n b) (whereAt : Copy n k → Location trees) (xs : List (Copy n k))
    (a : Copy n k) (present : a∈xs) (body : Fin b) (owned : (data.get a.site).body=some body) :
    let current := whereAt a
    ∃ (v : View (trees current.tree)) (y : Site v.tree) (bases : List (Site (trees current.tree))),
      atRoot ((bank data whereAt xs).get body) current.tree=some v ∧ v.site y=current.site ∧
      NativeVirtualTree.build _ bases=some v := by
  intro current
  obtain ⟨g,existsGroup,x,member,origin⟩ := NativeMemoryTargets.located data whereAt xs present owned
  let ys := (byBody data xs).get body
  have seen := atRoot_mem (roots whereAt ys) (ordered_roots whereAt ys) (group whereAt g)
    (List.mem_map.mpr ⟨g,existsGroup,rfl⟩)
  change atRoot (roots whereAt ys) (whereAt g.first).tree=NativeVirtualTree.build _ ((rows whereAt g).map Prod.snd) at seen
  let bases := (rows whereAt g).map Prod.snd
  have contains := (NativeVirtualTree.build_exact _ bases x).mpr (List.mem_map.mpr ⟨(a,x),member,rfl⟩)
  cases built : NativeVirtualTree.build _ bases with
  | none => simp [NativeVirtualTree.Contains,built] at contains
  | some v =>
    obtain ⟨y,traces⟩ : ∃ y, v.site y=x := by simpa [NativeVirtualTree.Contains,built] using contains
    change ∃ (v : View (trees (whereAt a).tree)) (y : Site v.tree) (bases : List (Site (trees (whereAt a).tree))),
      atRoot ((bank data whereAt xs).get body) (whereAt a).tree=some v ∧ v.site y=(whereAt a).site ∧
        NativeVirtualTree.build _ bases=some v
    rw [←origin]
    refine ⟨v,y,bases,?_,traces,built⟩
    have entry : (bank data whereAt xs).get body=roots whereAt ys := Vector.getElem_map ..
    rw [entry]
    exact seen.trans built

def plan (data : Table n b) (memory : NativeBodyMemory.Table n ℝ) (ε : ℝ)
    (whereAt : Copy n (2*c) → Location trees) (xs : List (Copy n (2*c)))
    (geometry : ∀ r : Fin count, HeightOrdered (trees r.val)) :
    (a : Copy n (2*c)) → Target (whereAt a).site :=
  let cache := bank data whereAt xs
  fun a =>
    let old := whereAt a
    if good : old.tree<count then
      let chosen := (data.get a.site).body.bind (fun body => atRoot (cache.get body) old.tree)
      target chosen (geometry ⟨old.tree,good⟩) old.site (direction a.role.role) (budget memory ε a)
    else ⟨NativePhysicalExtremes.fixed old.site,NativeScopedPlacements.old_anchor old.site,0⟩

/-- At every actual occupied soft reader, the program's stored answer
comes from the highest-affordable search in the unique common view.
The finite geometry index and true membership suffice to obtain it. -/
theorem computes (data : Table n b) (memory : NativeBodyMemory.Table n ℝ) (ε : ℝ)
    (whereAt : Copy n (2*c) → Location trees) (xs : List (Copy n (2*c)))
    (geometry : ∀ r : Fin count, HeightOrdered (trees r.val))
    (a : Copy n (2*c)) (present : a∈xs) (body : Fin b) (owned : (data.get a.site).body=some body)
    (bound : (whereAt a).tree<count) {front : Bool} (mode : direction a.role.role=some front) :
    let old := whereAt a
    let answer := plan data memory ε whereAt xs geometry a
    ∃ (v : View (trees old.tree)) (y : Site v.tree) (bases : List (Site (trees old.tree))),
      atRoot ((bank data whereAt xs).get body) old.tree=some v ∧
      v.site y=old.site ∧ NativeVirtualTree.build _ bases=some v ∧
      answer.position=(NativeBodyExtremes.lookup v (geometry ⟨old.tree,bound⟩) y (budget memory ε a)
        front (IndexedAffordablePlacement.prepare y)).1 ∧ answer.comparisons≤bases.length.log2+1 := by
  intro old answer
  obtain ⟨v,y,bases,stored,source,built⟩ := selects data whereAt xs a present body owned
  refine ⟨v,y,bases,stored,source,built,?_⟩
  have read := (v.project_exact _ y).mpr source
  let r : AffordablePlacement.Role v.tree := ⟨y,budget memory ε a,front,0⟩
  have tests := NativeBodyExtremes.comparisons (geometry ⟨old.tree,bound⟩) bases built r (IndexedAffordablePlacement.prepare y)
  simp only [answer,plan,old,dite_eq_left bound,owned,Option.bind_some,stored,mode,target]
  split
  · rename_i absent
    rw [read] at absent
    contradiction
  · rename_i z found
    have same := Option.some.inj (found.symm.trans read)
    subst z
    exact ⟨rfl,tests⟩

end UndirectedSSSP.NativeMemoryPlan

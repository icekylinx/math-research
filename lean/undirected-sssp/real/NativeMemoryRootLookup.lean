import NativeSortedLookup
import NativeMemoryPlan

/-! Shared per-body arrays of occupied roots. Every physical target uses
a binary query in its body's cached root array, and the returned view is
exactly the reference plan's view. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeMemoryRootLookup
open NativeCappedForest (ClockTree)
open NativeMemoryPlan (Root)
open NativeVirtualTree (View)
open NativeRoles (Table)
open NativeCopiedRows (Copy)
open NativeMemoryTargets (byBody byRoot)
open OrderedCuts (Location)
open BarrierOrder (HeightOrdered)
open SSSP.OrderedGrouping.Costs (sort sort_correct)
variable {n b c k count : Nat} {trees : Nat → ClockTree}

def read (row : Root trees) (i : Nat) : Option (View (trees i)) :=
  if same : row.index=i then same ▸ row.view else none

theorem linear (xs : List (Root trees)) (i : Nat) :
    NativeMemoryPlan.atRoot xs i=
      (xs.find? (fun row => decide (row.index=i))).bind (fun row => read row i) := by
  induction xs with
  | nil => rfl
  | cons row tail ih =>
    by_cases same : row.index=i
    · simp [NativeMemoryPlan.atRoot,List.find?_cons,read,same]
    · simp [NativeMemoryPlan.atRoot,List.find?_cons,read,same,ih]

def lookup (rows : Array (Root trees)) (i : Nat) : Option (View (trees i)) × Nat :=
  let found := NativeSortedLookup.lookup Root.index rows i
  (found.1.bind (fun row => read row i),found.2)

theorem lookup_exact (rows : Array (Root trees)) (i : Nat)
    (ordered : rows.toList.Pairwise (fun a b => a.index<b.index)) :
    (lookup rows i).1=NativeMemoryPlan.atRoot rows.toList i := by
  rw [linear]
  exact congrArg (fun found => found.bind (fun row => read row i)) (NativeSortedLookup.exact Root.index rows i ordered)

theorem lookup_comparisons (rows : Array (Root trees)) (i : Nat) :
    (lookup rows i).2≤rows.size.log2+2 := NativeSortedLookup.comparisons Root.index rows i

theorem roots_ordered (whereAt : Copy n c → Location trees) (xs : List (Copy n c)) :
    (NativeMemoryPlan.roots whereAt xs).Pairwise (fun a b => a.index<b.index) := by
  rw [NativeMemoryPlan.roots,List.pairwise_map]
  apply BodyRootVolume.run_separation (fun a => (whereAt a).tree)
  let prior (a b : Copy n c) := decide ((whereAt a).tree≤(whereAt b).tree)
  have trans (a b c : Copy n c) (ab : prior a b=true) (bc : prior b c=true) : prior a c=true :=
    decide_eq_true ((of_decide_eq_true ab).trans (of_decide_eq_true bc))
  have total (a b : Copy n c) : (prior a b || prior b a)=true := by simp [prior,le_total]
  rw [sort_correct]
  exact (List.pairwise_mergeSort trans total xs).imp fun paid => of_decide_eq_true paid

theorem roots_count (whereAt : Copy n c → Location trees) (xs : List (Copy n c)) :
    (NativeMemoryPlan.roots whereAt xs).length≤xs.length := by
  have bound (groups : List (BodyRootVolume.Run (Copy n c))) :
      groups.length≤(groups.flatMap BodyRootVolume.Run.members).length := by
    induction groups with
    | nil => simp
    | cons a tail ih =>
      simp only [List.length_cons,List.flatMap_cons,List.length_append,BodyRootVolume.Run.members]
      omega
  have fits := bound (byRoot whereAt xs).1
  rw [byRoot,BodyRootVolume.runs_flatten,sort_correct,List.length_mergeSort] at fits
  simpa only [NativeMemoryPlan.roots,List.length_map,byRoot,sort_correct] using fits

def bank (data : Table n b) (whereAt : Copy n c → Location trees) (xs : List (Copy n c)) :
    Vector (Array (Root trees)) b := (NativeMemoryPlan.bank data whereAt xs).map List.toArray

theorem bank_read (data : Table n b) (whereAt : Copy n c → Location trees) (xs : List (Copy n c))
    (body : Fin b) (i : Nat) :
    (lookup ((bank data whereAt xs).get body) i).1=
      NativeMemoryPlan.atRoot ((NativeMemoryPlan.bank data whereAt xs).get body) i := by
  have first : (bank data whereAt xs).get body=((NativeMemoryPlan.bank data whereAt xs).get body).toArray :=
    Vector.getElem_map ..
  have next : (NativeMemoryPlan.bank data whereAt xs).get body=NativeMemoryPlan.roots whereAt ((byBody data xs).get body) :=
    Vector.getElem_map ..
  rw [first,next]
  exact lookup_exact _ _ (by simpa only [List.toList_toArray] using roots_ordered whereAt ((byBody data xs).get body))

theorem bank_size (data : Table n b) (whereAt : Copy n c → Location trees) (xs : List (Copy n c))
    (body : Fin b) : ((bank data whereAt xs).get body).size≤((byBody data xs).get body).length := by
  have first : (bank data whereAt xs).get body=((NativeMemoryPlan.bank data whereAt xs).get body).toArray :=
    Vector.getElem_map ..
  have next : (NativeMemoryPlan.bank data whereAt xs).get body=NativeMemoryPlan.roots whereAt ((byBody data xs).get body) :=
    Vector.getElem_map ..
  rw [first,next,List.size_toArray]
  exact roots_count _ _

def plan (data : Table n b) (memory : NativeBodyMemory.Table n ℝ) (ε : ℝ)
    (whereAt : Copy n (2*c) → Location trees) (xs : List (Copy n (2*c)))
    (geometry : ∀r : Fin count,HeightOrdered (trees r.val)) :
    (a : Copy n (2*c)) → NativeMemoryTargets.Target (whereAt a).site :=
  let cache := bank data whereAt xs
  fun a =>
    let old := whereAt a
    if good : old.tree<count then
      let chosen := (data.get a.site).body.bind (fun body => (lookup (cache.get body) old.tree).1)
      NativeMemoryTargets.target chosen (geometry ⟨old.tree,good⟩) old.site
        (NativeMemoryTargets.direction a.role.role) (NativeMemoryTargets.budget memory ε a)
    else ⟨NativePhysicalExtremes.fixed old.site,NativeScopedPlacements.old_anchor old.site,0⟩

theorem plan_exact (data : Table n b) (memory : NativeBodyMemory.Table n ℝ) (ε : ℝ)
    (whereAt : Copy n (2*c) → Location trees) (xs : List (Copy n (2*c)))
    (geometry : ∀r : Fin count,HeightOrdered (trees r.val)) :
    plan data memory ε whereAt xs geometry=NativeMemoryPlan.plan data memory ε whereAt xs geometry := by
  funext a
  have same : (data.get a.site).body.bind (fun body => (lookup ((bank data whereAt xs).get body) (whereAt a).tree).1)=
      (data.get a.site).body.bind (fun body => NativeMemoryPlan.atRoot ((NativeMemoryPlan.bank data whereAt xs).get body) (whereAt a).tree) := by
    cases owned : (data.get a.site).body with
    | none => rfl
    | some body => exact bank_read data whereAt xs body (whereAt a).tree
  unfold plan NativeMemoryPlan.plan
  simp only [same]

end UndirectedSSSP.NativeMemoryRootLookup

import NativeAssignedFlatEulerTags
import NativeSoftBodyEulerQueries

/-! Build one plateau payload per original Euler slot and read the
normalized LCA word by the raw minimum's integer owner slot. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedFlatEuler
open NativeCappedForest (ClockTree)
open NativeSoftBodyEulerWords (Word Layout name owner prepare interval tour)
open NativeAssignedFlatEulerTags (select inheritWord)
open NativeClockLCA (size offset)
open AffordablePlacement (Container front rear span)
open BarrierOrder (HeightOrdered unit)
open MarkTree (Site)
variable {t : ClockTree}

private def wordAt : {t : ClockTree} → Layout t → Nat → Nat → Word
  | _,.leaf _,b,e => ⟨b,b+2,e,0⟩
  | _,.fork l w _ width _,b,e => ⟨b,b+width,e+tour l+1,w⟩

private theorem wordAt_exact (t : ClockTree) (b e : Nat) :
    wordAt (prepare t) b e=name b e (.here : Container t) := by
  cases t <;> simp [wordAt,prepare,name,front,rear,owner,Container.height,unit,Nat.add_assoc]

structure Pass where
  words : List Word
  comparisons : Nat

private def test : Option Word→Nat
  | none => 0
  | some _ => 1

def run : {t : ClockTree} → Layout t → Nat → Nat → Option Word → List Word → Pass
  | _,s@(.leaf _),b,e,roof,tail =>
    ⟨inheritWord roof (wordAt s b e)::tail,test roof⟩
  | _,s@(.fork l _ r _ _),b,e,roof,tail =>
    let head := inheritWord roof (wordAt s b e)
    let high := run r (b+interval l+2) (e+tour l+2) (some head) (head::tail)
    let low := run l (b+1) (e+1) (some head) (head::high.words)
    ⟨head::low.words,test roof+low.comparisons+high.comparisons⟩

private def tape : (t : ClockTree) → (Container t→Word) → List Word
  | .vertex _,tag => [tag .here]
  | .join l _ r,tag =>
    tag .here::(tape l (tag ∘ Container.left)++tag .here::(tape r (tag ∘ Container.right)++[tag .here]))

private theorem count (t : ClockTree) (tag : Container t→Word) : (tape t tag).length=size t := by
  induction t with
  | vertex => rfl
  | join l w r il ir => simp only [tape,List.length_cons,List.length_append,List.length_singleton,il,ir,size];omega

private theorem owner_lt (c : Container t) : owner c<size t := by
  induction c with
  | @here t => cases t <;> simp only [owner,size] <;> omega
  | left c ih => simp only [owner,size];omega
  | right c ih => simp only [owner,size];omega

private theorem tape_read (c : Container t) (tag : Container t→Word) :
    (tape t tag)[owner c]?=some (tag c) := by
  induction c with
  | @here t =>
    cases t with
    | vertex => rfl
    | join l w r =>
      simp only [tape,owner,List.getElem?_cons_succ,List.getElem?_append_right (by rw [count]),
        count,Nat.sub_self,List.getElem?_cons_zero]
  | left c ih =>
    simp only [tape,owner,Nat.add_comm 1,List.getElem?_cons_succ,
      List.getElem?_append_left (by rw [count];exact owner_lt c)]
    exact ih _
  | @right l w r c ih =>
    simp only [tape,owner,show size l+2+owner c=(size l+(owner c+1))+1 by omega,
      List.getElem?_cons_succ,List.getElem?_append_right (by rw [count];omega),count,Nat.add_sub_cancel_left]
    exact ih _

private theorem emitted (t : ClockTree) (b e : Nat) (roof : Option Word) (tail : List Word) :
    (run (prepare t) b e roof tail).words=tape t (fun c => select c b e roof)++tail := by
  induction t generalizing b e roof tail with
  | vertex m => simp [run,prepare,wordAt,tape,select,name,front,rear,owner,Container.height,unit]
  | join l w r il ir =>
    have root := wordAt_exact (.join l w r) b e
    simp only [prepare] at root
    simp only [prepare,run,NativeSoftBodyEulerWords.interval_exact,NativeSoftBodyEulerWords.tour_exact,
      il,ir,tape,select,root,Function.comp_def,List.cons_append,List.append_assoc,List.singleton_append]

theorem comparisons (t : ClockTree) (b e : Nat) (roof : Option Word) (tail : List Word) :
    (run (prepare t) b e roof tail).comparisons≤NativeClockBlueprint.size t := by
  induction t generalizing b e roof tail with
  | vertex => cases roof <;> simp [prepare,run,test,NativeClockBlueprint.size]
  | join l w r il ir =>
    let head := inheritWord roof (wordAt (prepare (.join l w r)) b e)
    let high := run (prepare r) (b+interval (prepare l)+2) (e+tour (prepare l)+2) (some head) (head::tail)
    have forLeft := il (b+1) (e+1) (some head) (head::high.words)
    have forRight := ir (b+interval (prepare l)+2) (e+tour (prepare l)+2) (some head) (head::tail)
    have own : test roof≤1 := by cases roof <;> decide
    change test roof + (run (prepare l) (b+1) (e+1) (some head) (head::high.words)).comparisons +
      high.comparisons≤1+NativeClockBlueprint.size l+NativeClockBlueprint.size r
    exact add_le_add (add_le_add own forLeft) forRight

def cache (t : ClockTree) : Array Word := (run (prepare t) 0 0 none []).words.toArray

theorem allocated (t : ClockTree) : (cache t).size=size t := by simp [cache,emitted,count]

theorem stored (shape : HeightOrdered t) (c : Container t) :
    (cache t)[owner c]?=some (name 0 0 (NativePlateauHosts.promote c)) := by
  simp only [cache,List.getElem?_toArray,emitted,List.append_nil,tape_read,NativeAssignedFlatEulerTags.actual shape]

def query (idx : NativeSoftBodyEulerQueries.Index) (payload : Array Word) (i j : Nat) : Word :=
  let raw := NativeSoftBodyEulerQueries.query idx i j
  payload[raw.ownerSlot]?.getD raw

theorem query_exact (shape : HeightOrdered t) (x y : Site t) :
    query (NativeSoftBodyEulerQueries.build t) (cache t) (offset x) (offset y)=
      name 0 0 (NativeAssignedFlatLCA.joint shape x y).val := by
  rw [query,NativeSoftBodyEulerQueries.query_exact]
  change ((cache t)[0+owner (NativeVirtualRosters.lca x y)]?).getD _=_
  rw [Nat.zero_add,stored shape]
  rfl

end UndirectedSSSP.NativeAssignedFlatEuler

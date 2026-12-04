import NativePlanningDepths
import PaddedBalls

/-! The sum of the two root distances minus twice the physical LCA's
root distance is realized by the two actual MST arms. This gives the
numbered-edge pruning test a feasible route even for a loop or a
parallel edge. -/
noncomputable section
namespace UndirectedSSSP.NativePlanningRoutes
open scoped NNReal
open OriginalSSSP (Edges)
open MSTTreeBuilder (Named Good)
open EulerAncestors (Anc Proper)
open NativePlanningDepths (value)
open LocalArms (Uses Price physical)
open PathBound (Weighted)
variable {n m : Nat} (es : Edges n m)

def Kept (ids : List (Fin m)) (x : Fin n) (w : ℝ) (y : Fin n) := ∃i∈ids,Uses es x i y ∧ Price es i=w

private theorem mirror (ids : List (Fin m)) {x y : Fin n} {w : ℝ} (e : Kept es ids x w y) : Kept es ids y w x := by
  obtain ⟨i,found,arc,cost⟩ := e; exact ⟨i,found,arc.reverse,cost⟩

theorem original {ids : List (Fin m)} {u v : Fin n} {z : ℝ} (walk : Weighted (Kept es ids) u v z) : Weighted (physical es) u v z := by
  induction walk with
  | nil => exact .nil _
  | cons e _ ih => obtain ⟨i,_,arc,cost⟩ := e; exact .cons ⟨i,arc,cost⟩ ih

theorem arm {ids : List (Fin m)} {t : Named n m} (ok : Good (OriginalLocal.tagged es) ids t) {u v : Fin n} (below : Anc t u v) :
    ∃w : ℝ≥0,value es t u+w=value es t v ∧ Weighted (Kept es ids) u v (w:ℝ) := by
  induction ok generalizing u v with
  | vertex x =>
    obtain ⟨rfl,rfl⟩ := below
    exact ⟨0,add_zero _,.nil _⟩
  | @join l r gl gr d numbered source target disjoint il ir =>
    have lval (x : Fin n) (h : x∈l.sites) : value es (.join l d r) x=value es l x :=
      ite_eq_right (Finset.disjoint_left.mp disjoint h)
    have rval (x : Fin n) (h : x∈r.sites) : value es (.join l d r) x=(es.get d.1).weight+value es r x := ite_eq_left h
    rcases below with left|right|⟨rfl,below⟩
    · obtain ⟨w,travel,path⟩ := il left
      obtain ⟨a,b⟩ := EulerAncestors.supports left
      exact ⟨w,by rw [lval _ a,lval _ b,travel],path⟩
    · obtain ⟨w,travel,path⟩ := ir right
      obtain ⟨a,b⟩ := EulerAncestors.supports right
      exact ⟨w,by rw [rval _ a,rval _ b,add_assoc,travel],path⟩
    · obtain ⟨w,travel,path⟩ := ir (EulerAncestors.all_below below)
      have hit : Uses es (TruncatedPrim.tail (OriginalLocal.tagged es) d) d.1 (TruncatedPrim.head (OriginalLocal.tagged es) d) := by
        obtain ⟨i,side⟩ := d
        exact ⟨_,rfl,rfl,by cases side; exact .inl ⟨rfl,rfl⟩; exact .inr ⟨rfl,rfl⟩⟩
      rw [source,target] at hit
      have h : w=value es r v := by rwa [NativePlanningDepths.root es (EulerAncestors.from_graph gr),zero_add] at travel
      refine ⟨(es.get d.1).weight+w,?_,?_⟩
      · rw [lval _ (MSTTreeBuilder.root_mem l),NativePlanningDepths.root es (EulerAncestors.from_graph gl),zero_add,rval _ below,h]
      · have arc : Kept es ids l.root ((es.get d.1).weight:ℝ) r.root := ⟨d.1,numbered,hit,rfl⟩
        exact_mod_cast Weighted.cons arc path

theorem detour {ids : List (Fin m)} {t : Named n m} (good : Good (OriginalLocal.tagged es) ids t) (x y : Fin n)
    (hx : x∈t.sites) (hy : y∈t.sites) :
    let u := IndexedLCA.query t (IndexedLCA.build t) x y
    ∃d : ℝ≥0,(value es t u+value es t u)+d=value es t x+value es t y ∧ Weighted (Kept es ids) x y (d:ℝ) := by
  let u := IndexedLCA.query t (IndexedLCA.build t) x y
  have pivot := IndexedLCA.original good hx hy
  obtain ⟨a,xa,ax⟩ := arm es good pivot.1
  obtain ⟨b,yb,by_⟩ := arm es good pivot.2.1
  refine ⟨a+b,?_,?_⟩
  · change (value es t u+value es t u)+(a+b)=_
    calc
      _ = (value es t u+a)+(value es t u+b) := by ring
      _ = _ := congrArg₂ (·+·) xa yb
  · exact_mod_cast DictionaryFailures.append_walk (g:=Kept es ids) (PaddedBalls.reverse_walk (edge:=Kept es ids) (fun h => mirror es ids h) ax) by_

end UndirectedSSSP.NativePlanningRoutes

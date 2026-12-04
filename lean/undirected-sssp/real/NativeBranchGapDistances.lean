import NativeNamedPreorderCuts
import NativeBranchPieceBanks

/-! The physical gap between two representatives is read using cached
root lengths and one LCA. Its value is the sum of the actual tree edges
whose fundamental cuts separate the representatives. -/
noncomputable section
namespace UndirectedSSSP.NativeBranchGapDistances
open scoped NNReal
open OriginalSSSP (Edges)
open MSTTreeBuilder (Named)
open EulerAncestors (Proper Lowest)
open NativeNamedPreorderCuts (Cut cuts ancestry)
open NativeSmallBranchInput (Input rooted)
open LocalArms (physical)
open PathBound (Weighted)
variable {n m h : Nat} (es : Edges n m)

def inside (c : Cut n m) (x : Fin n) := if x∈c.below then (es.get c.id).weight else 0

def cross (c : Cut n m) (x y : Fin n) := if decide (x∈c.below)=decide (y∈c.below) then 0 else (es.get c.id).weight

private theorem outside {t : Named n m} (ok : Proper t) {x : Fin n} (away : x∉t.sites) :
    ((cuts t).map (fun c => inside es c x)).sum=0 := by
  have eq := List.map_congr_left (l:=cuts t) (f:=fun c => inside es c x) (g:=fun _ => (0:ℝ≥0))
    (fun c mem => ite_eq_right (fun h => away ((ancestry ok mem).1 h)))
  rw [eq];simp

theorem depth {t : Named n m} (ok : Proper t) (x : Fin n) (present : x∈t.sites) :
    NativePlanningDepths.value es t x=((cuts t).map (fun c => inside es c x)).sum := by
  induction ok with
  | leaf v => rfl
  | @join l r d gl gr sep il ir =>
    have dis := Finset.disjoint_left.mp sep
    rcases Finset.mem_union.mp present with hl|hr
    · have no := dis hl
      simp only [NativePlanningDepths.value,ite_eq_right no,cuts,List.map_cons,List.map_append,List.sum_cons,List.sum_append,il hl,outside es gr no,add_zero]
      rw [inside,ite_eq_right no,zero_add]
    · have no : x∉l.sites := fun yes => dis yes hr
      simp only [NativePlanningDepths.value,ite_eq_left hr,cuts,List.map_cons,List.map_append,List.sum_cons,List.sum_append,ir hr,outside es gl no,zero_add]
      rw [inside,ite_eq_left hr]

theorem difference {t : Named n m} (ok : Proper t) {u x y : Fin n} (low : Lowest t u x y) :
    (NativePlanningDepths.value es t u+NativePlanningDepths.value es t u)+
      ((cuts t).map (fun c => cross es c x y)).sum=NativePlanningDepths.value es t x+NativePlanningDepths.value es t y := by
  have atX := EulerAncestors.supports low.1
  have atY := EulerAncestors.supports low.2.1
  rw [depth es ok _ atX.1,depth es ok _ atX.2,depth es ok _ atY.2]
  have sum (cs : List (Cut n m)) (present : cs⊆cuts t) :
      ((cs.map (fun c => inside es c u)).sum+(cs.map (fun c => inside es c u)).sum)+(cs.map (fun c => cross es c x y)).sum=
        (cs.map (fun c => inside es c x)).sum+(cs.map (fun c => inside es c y)).sum := by
    induction cs with
    | nil => simp
    | cons c rest ih =>
      have eq := NativeNamedPreorderCuts.intersection ok (present List.mem_cons_self) low
      have tail := ih (fun _ h => present (List.mem_cons_of_mem c h))
      have one : inside es c u+inside es c u+cross es c x y=inside es c x+inside es c y := by
        by_cases l : x∈c.below <;> by_cases r : y∈c.below <;> simp [inside,cross,eq,l,r]
      simp only [List.map_cons,List.sum_cons]
      calc _ = (inside es c u+inside es c u+cross es c x y)+
                  (((rest.map (fun c => inside es c u)).sum+(rest.map (fun c => inside es c u)).sum)+(rest.map (fun c => cross es c x y)).sum) := by ac_rfl
           _ = _ := by rw [one,tail];ac_rfl
  exact sum _ (fun _ h => h)

variable (P : Input n m h)
def quote : Fin n→Fin n→ℝ≥0 :=
  let t := (rooted P).tree
  let index := IndexedLCA.build t
  let len := NativePlanningDepths.table P.edges t
  fun x y =>
    let a := len.get (IndexedLCA.query t index x y)
    (len.get x+len.get y)-(a+a)

theorem price (x y : Fin n) : quote P x y=(((cuts (rooted P).tree).map (fun c => cross P.edges c x y)).sum) := by
  let t := rooted P
  let u := IndexedLCA.query t.tree (IndexedLCA.build t.tree) x y
  have all (a : Fin n) : a∈t.tree.sites := t.allSites ▸ Finset.mem_univ _
  have low : Lowest t.tree u x y := IndexedLCA.original t.valid (all x) (all y)
  have exact_ := difference P.edges (EulerAncestors.from_graph t.valid) low
  change (NativePlanningDepths.table P.edges t.tree).get x+(NativePlanningDepths.table P.edges t.tree).get y-
    ((NativePlanningDepths.table P.edges t.tree).get u+(NativePlanningDepths.table P.edges t.tree).get u)=_
  rw [NativePlanningDepths.read P.edges (EulerAncestors.from_graph t.valid) (all x),NativePlanningDepths.read P.edges (EulerAncestors.from_graph t.valid) (all y),NativePlanningDepths.read P.edges (EulerAncestors.from_graph t.valid) (all u),←exact_,add_tsub_cancel_left]

theorem realized (x y : Fin n) : Weighted (physical P.edges) x y (quote P x y:ℝ) := by
  let t := rooted P
  obtain ⟨d,ds,route⟩ := NativePlanningRoutes.detour P.edges t.valid x y (t.allSites ▸ Finset.mem_univ _) (t.allSites ▸ Finset.mem_univ _)
  have sum := difference P.edges (EulerAncestors.from_graph t.valid) (IndexedLCA.original t.valid (t.allSites ▸ Finset.mem_univ x) (t.allSites ▸ Finset.mem_univ y))
  have eq := add_left_cancel (ds.trans sum.symm)
  rw [price]
  exact eq ▸ NativePlanningRoutes.original P.edges route

end UndirectedSSSP.NativeBranchGapDistances

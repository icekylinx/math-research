import NativeBranchGapDistances

/-! The shared LCA and root-length cache of a genuine numbered tree
defines its path metric. Its query uses one LCA and three array reads.
The fundamental-cut expression proves the triangle inequality and
charges every retained physical row only its own input weight. -/

noncomputable section
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativeTreeMetricIndex
open scoped NNReal
open OriginalSSSP (Edges)
open MSTTreeBuilder (Named Good)
open NativeNamedPreorderCuts (Cut cuts)
open NativeBranchGapDistances (cross)
open PathBound (Weighted)
open LocalArms (Uses Price)
variable {n m : Nat} (es : Edges n m)

def distance (t : Named n m) (x y : Fin n) : ℝ≥0 :=
  ((cuts t).map (fun c => cross es c x y)).sum

def query (t : Named n m) : Fin n→Fin n→ℝ≥0 :=
  let index := IndexedLCA.build t
  let lengths := NativePlanningDepths.table es t
  fun x y =>
    let p := lengths.get (IndexedLCA.query t index x y)
    lengths.get x+lengths.get y-(p+p)

theorem exact {ids : List (Fin m)} {t : Named n m} (good : Good (OriginalLocal.tagged es) ids t)
    (x y : Fin n) (left : x∈t.sites) (right : y∈t.sites) : query es t x y=distance es t x y := by
  let p := IndexedLCA.query t (IndexedLCA.build t) x y
  have low := IndexedLCA.original good left right
  have all := NativeBranchGapDistances.difference es (EulerAncestors.from_graph good) low
  have atP := (EulerAncestors.supports low.1).1
  change (NativePlanningDepths.table es t).get x+(NativePlanningDepths.table es t).get y-
    ((NativePlanningDepths.table es t).get p+(NativePlanningDepths.table es t).get p)=_
  rw [NativePlanningDepths.read es (EulerAncestors.from_graph good) left,
    NativePlanningDepths.read es (EulerAncestors.from_graph good) right,
    NativePlanningDepths.read es (EulerAncestors.from_graph good) atP,←all,add_tsub_cancel_left]
  rfl

theorem self (t : Named n m) (x : Fin n) : distance es t x x=0 := by
  simp [distance,cross]

theorem symmetric (t : Named n m) (x y : Fin n) : distance es t x y=distance es t y x := by
  unfold distance
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  simp only [cross,eq_comm]

theorem triangle (t : Named n m) (x y z : Fin n) : distance es t x z≤distance es t x y+distance es t y z := by
  have one (c : Cut n m) : cross es c x z≤cross es c x y+cross es c y z := by
    by_cases a : x∈c.below <;> by_cases b : y∈c.below <;> by_cases c' : z∈c.below <;> simp [cross,a,b,c']
  unfold distance
  induction cuts t with
  | nil => simp only [List.map_nil,List.sum_nil,zero_add,le_refl]
  | cons c rest ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (add_le_add (one c) ih).trans_eq (by ac_rfl)

private theorem charge {ids : List (Fin m)} {t : Named n m} (good : Good (OriginalLocal.tagged es) ids t)
    (j : Fin m) (retained : j∈t.ids) {x y : Fin n} (edge : Uses es x j y) (c : Cut n m) (present : c∈cuts t) :
    cross es c x y≤if c.id=j then (es.get j).weight else 0 := by
  by_cases same : decide (x∈c.below)=decide (y∈c.below)
  · simp only [cross,ite_eq_left same]
    exact zero_le
  · have id : j=c.id := by
      apply (NativeNamedPreorderCuts.fundamental good present).only j retained
      change decide ((es.get j).left∈c.below)≠decide ((es.get j).right∈c.below)
      obtain ⟨row,read,_,direction⟩ := edge
      obtain rfl := Option.some.inj read
      rcases direction with ⟨left,right⟩|⟨right,left⟩ <;> rw [left,right]
      · exact same
      · exact Ne.symm same
    simp only [cross,ite_eq_right same,←id,ite_true,le_refl]

private theorem single_sum {α β : Type*} [DecidableEq β] (key : α→β) (a : β) (price : ℝ≥0)
    (xs : List α) (unique : (xs.map key).Nodup) :
    (xs.map (fun x => if key x=a then price else 0)).sum≤price := by
  have absent (ys : List α) (away : a∉ys.map key) : (ys.map (fun x => if key x=a then price else 0)).sum=0 := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      have no : key y≠a := fun eq => away (eq ▸ List.mem_cons_self)
      have rest : a∉ys.map key := fun member => away (List.mem_cons_of_mem _ member)
      simp only [List.map_cons,List.sum_cons,ite_eq_right no,ih rest,zero_add]
  induction xs with
  | nil => exact zero_le
  | cons x xs ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp unique
    by_cases same : key x=a
    · have no : a∉xs.map key := same ▸ fresh
      simp only [List.map_cons,List.sum_cons,ite_eq_left same,absent xs no,add_zero,le_refl]
    · simp only [List.map_cons,List.sum_cons,ite_eq_right same,zero_add]
      exact ih distinct

theorem row {ids : List (Fin m)} {t : Named n m} (good : Good (OriginalLocal.tagged es) ids t)
    (j : Fin m) (retained : j∈t.ids) {x y : Fin n} (edge : Uses es x j y) :
    distance es t x y≤(es.get j).weight := by
  have each (cs : List (Cut n m)) (inside : cs⊆cuts t) :
      (cs.map (fun c => cross es c x y)).sum≤(cs.map (fun c => if c.id=j then (es.get j).weight else 0)).sum := by
    induction cs with
    | nil => exact le_rfl
    | cons c rest ih =>
      exact add_le_add (charge es good j retained edge c (inside List.mem_cons_self))
        (ih (fun _ member => inside (List.mem_cons_of_mem _ member)))
  have distinct : ((cuts t).map Cut.id).Nodup := by
    rw [NativeNamedPreorderCuts.ids_at]
    exact NativeSpanningIds.separate good
  exact (each _ (fun _ member => member)).trans (single_sum Cut.id j (es.get j).weight (cuts t) distinct)

theorem walk {ids : List (Fin m)} {t : Named n m} (good : Good (OriginalLocal.tagged es) ids t)
    {x y : Fin n} {price : ℝ} (path : Weighted (NativePlanningRoutes.Kept es t.ids) x y price) :
    (distance es t x y:ℝ)≤price := by
  induction path with
  | nil x => rw [self];exact le_rfl
  | @cons x y z first rest edge path ih =>
    obtain ⟨i,present,incidence,cost⟩ := edge
    have step : (distance es t x y:ℝ)≤first := by
      rw [←cost]
      exact_mod_cast row es good i present incidence
    have join : (distance es t x z:ℝ)≤(distance es t x y:ℝ)+(distance es t y z:ℝ) := by
      exact_mod_cast triangle es t x y z
    exact join.trans (add_le_add step ih)

theorem quoted_walk {ids : List (Fin m)} {t : Named n m} (good : Good (OriginalLocal.tagged es) ids t)
    {x y : Fin n} (left : x∈t.sites) (right : y∈t.sites) {price : ℝ}
    (path : Weighted (NativePlanningRoutes.Kept es t.ids) x y price) : (query es t x y:ℝ)≤price := by
  rw [exact es good x y left right]
  exact walk es good path

theorem realized {ids : List (Fin m)} {t : Named n m} (good : Good (OriginalLocal.tagged es) ids t)
    (x y : Fin n) (left : x∈t.sites) (right : y∈t.sites) :
    Weighted (NativePlanningRoutes.Kept es ids) x y (query es t x y:ℝ) := by
  obtain ⟨d,formula,path⟩ := NativePlanningRoutes.detour es good x y left right
  have difference := NativeBranchGapDistances.difference es (EulerAncestors.from_graph good)
    (IndexedLCA.original good left right)
  have same : d=distance es t x y := add_left_cancel (formula.trans difference.symm)
  rw [exact es good x y left right]
  exact same ▸ path

end UndirectedSSSP.NativeTreeMetricIndex

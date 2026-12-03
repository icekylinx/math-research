import TruncatedPrim
import Mathlib.Data.Finset.Max

/-! Turn actual cheapest-cut witnesses into a bottleneck replacement law. A
heavy maximum edge is removed by projecting its opposite cut side onto its
endpoint. All other edges on the current path stay within one side. -/
namespace UndirectedSSSP.MSTCutReplacement
open TruncatedPrim Finset

def Arc (g : Graph n m W) (L : Finset (Fin m)) (u v : Site n) : Prop :=
  ∃d : Dart m,d.1∈L ∧ tail g d=u ∧ head g d=v

abbrev Reach (g : Graph n m W) (L : Finset (Fin m)) := Bottleneck.Path (Arc g L)

private theorem images (g : Graph n m W) {a b : Finset (Fin m)} (f : Site n→Site n)
    (edge : ∀x y,Arc g a x y → Reach g b (f x) (f y)) {x y : Site n} (p : Reach g a x y) :
    Reach g b (f x) (f y) := by
  induction p with
  | nil => exact .nil _
  | cons h _ ih => exact (edge _ _ h).append ih

private theorem source_side [LinearOrder W] (g : Graph n m W) (S : Finset (Site n))
    (f : Fin m) (p : Dart m) (low : ∀q,eligible g S q→price g p≤price g q)
    (small : (g.edge f).cost<price g p) : (g.edge f).x∈S ↔ (g.edge f).y∈S := by
  constructor
  · intro x
    by_contra y
    exact (not_le_of_gt small) (low (f,false) ⟨x,y⟩)
  · intro y
    by_contra x
    exact (not_le_of_gt small) (low (f,true) ⟨y,x⟩)

private theorem unchanged [LinearOrder W] (g : Graph n m W) (S : Finset (Site n))
    (p : Dart m) (low : ∀q,eligible g S q→price g p≤price g q) (d : Dart m)
    (cheaper : price g d≤price g p) (different : d.1≠p.1) : tail g d∈S ↔ head g d∈S := by
  have bad : ¬ eligible g S d := fun crossing => different (g.unique (le_antisymm cheaper (low d crossing)))
  obtain ⟨i,dir⟩ := d
  let rev : Dart m := (i,!dir)
  have switch : tail g rev=head g (i,dir) ∧ head g rev=tail g (i,dir) := by cases dir <;> exact ⟨rfl,rfl⟩
  have noRev : ¬eligible g S rev := fun cross => different (g.unique (le_antisymm cheaper (low rev cross)))
  constructor
  · intro a; by_contra b; exact bad ⟨a,b⟩
  · intro b; by_contra a; exact noRev ⟨switch.1 ▸ b,switch.2 ▸ a⟩

/-- The one possible crossing ID is collapsed to a single endpoint. An actual
finite path on the remaining side therefore survives removal of the maximum. -/
theorem erase_maximum [LinearOrder W] (g : Graph n m W) (L : Finset (Fin m)) (f e : Fin m)
    (witness : CutWitness g e) (maximum : ∀i∈L,(g.edge i).cost≤(g.edge e).cost)
    (small : (g.edge f).cost<(g.edge e).cost) (walk : Reach g L (g.edge f).x (g.edge f).y) :
    Reach g (L.erase e) (g.edge f).x (g.edge f).y := by
  obtain ⟨S,p,id,cut,low⟩ := witness
  subst e
  let x := (g.edge f).x
  let y := (g.edge f).y
  have inside : x∈S ↔ y∈S := source_side g S f p low small
  let anchor := if x∈S then tail g p else head g p
  let proj := fun z : Site n => if (z∈S ↔ x∈S) then z else anchor
  have keepX : proj x=x := by simp [proj]
  have keepY : proj y=y := by simp [proj,inside.symm]
  have collapse : proj (tail g p)=proj (head g p) := by
    obtain ⟨a,b⟩ := cut
    by_cases yes : x∈S <;> simp [proj,anchor,a,b,yes]
  have each (u v : Site n) (h : Arc g L u v) : Reach g (L.erase p.1) (proj u) (proj v) := by
    obtain ⟨d,member,rfl,rfl⟩ := h
    by_cases same : d.1=p.1
    · have eq : proj (tail g d)=proj (head g d) := by
        obtain ⟨i,di⟩ := d; obtain ⟨j,dj⟩ := p
        change i=j at same; subst j
        cases di <;> cases dj <;> first | exact collapse | exact collapse.symm
      rw [eq]; exact .nil _
    · have side := unchanged g S p low d (maximum d.1 member) same
      by_cases take : tail g d∈S ↔ x∈S
      · have last := side.symm.trans take
        simp only [proj,if_pos take,if_pos last]
        exact .cons ⟨d,Finset.mem_erase.mpr ⟨same,member⟩,rfl,rfl⟩ (.nil _)
      · have last : ¬(head g d∈S ↔ x∈S) := fun h => take (side.trans h)
        simp only [proj,if_neg take,if_neg last]; exact .nil _
  have out := images g proj each walk
  change Reach g (L.erase p.1) (proj x) (proj y) at out
  rwa [keepX,keepY] at out

/-- Every original input edge whose endpoints are connected by certified
selected IDs has a replacement through selected IDs of at most its own key.
No global sort is performed by the producing algorithm. -/
theorem replacement [LinearOrder W] (g : Graph n m W) (L : Finset (Fin m)) (f : Fin m)
    (witness : ∀i∈L,CutWitness g i) (path : Reach g L (g.edge f).x (g.edge f).y) :
    Reach g (L.filter (fun i => (g.edge i).cost≤(g.edge f).cost)) (g.edge f).x (g.edge f).y := by
  by_cases stop : ∀i∈L,(g.edge i).cost≤(g.edge f).cost
  · exact path.mono (fun ⟨d,h,a,b⟩ => ⟨d,Finset.mem_filter.mpr ⟨h,stop d.1 h⟩,a,b⟩)
  · have nonempty : L.Nonempty := by
      by_contra none
      have eq : L=∅ := by simpa using none
      simp [eq] at stop
    obtain ⟨e,here,top⟩ := Finset.exists_max_image L (fun i => (g.edge i).cost) nonempty
    have above : (g.edge f).cost<(g.edge e).cost := by
      by_contra! le
      exact stop (fun i hi => (top i hi).trans le)
    have small := erase_maximum g L f e (witness e here) top above path
    have next := replacement g (L.erase e) f (fun i hi => witness i (Finset.mem_of_mem_erase hi)) small
    apply next.mono
    rintro _ _ ⟨d,withFee,tailEq,headEq⟩
    obtain ⟨chosen,cost⟩ := Finset.mem_filter.mp withFee
    exact ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase chosen,cost⟩,tailEq,headEq⟩
termination_by L.card
decreasing_by exact Finset.card_erase_lt_of_mem here

end UndirectedSSSP.MSTCutReplacement

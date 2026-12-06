import NativeBranchGapBills

/-! The opening reserve of each small-branch atom is the sum of its own
retained tree rows, materialized by one sparse scatter. It pays the distance
from every exit to the representative. Over all atoms the reserves divided
by the actual cell width cost at most two per input tree edge. -/
noncomputable section
namespace UndirectedSSSP.NativeBranchReserves
open scoped NNReal
open NativeSmallBranchInput (Input rooted)
open NativeBranchDispatch (Atom atom representative)
open NativeBranchAtomTrees (treeRows)
open NativeBranchGapDistances (cross quote)
open NativeNamedPreorderCuts (Cut cuts)
open LocalArms (Uses)
variable {n m h : Nat} (P : Input n m h)
set_option quotPrecheck false
local notation "G" => NativeBranchCalendarGeometry.ofInput P
local notation "win" => (NativeBranchWindows.windows G).get

def batches :=
  let owners := (NativeBareComponents.partition P.edges (NativeBranchDispatch.flags P)).2.owner
  BusinessIndex.bucketed (fun i => some (owners.get (P.edges.get i).left)) (treeRows P)

def table : Vector ℝ≥0 (NativeBareComponents.partition P.edges (NativeBranchDispatch.flags P)).1 :=
  (batches P).map (fun xs => (xs.map (fun i => (P.edges.get i).weight)).sum)

def unit (a : Atom P) := (win (representative P a)).low/32

theorem listed (a : Atom P) (i : Fin m) : i∈(batches P).get a ↔ i∈treeRows P ∧ atom P (P.edges.get i).left=a := by
  rw [batches,BusinessIndex.bucketed_at,List.mem_filter]
  simp only [decide_eq_true_eq,Option.some.injEq]

private theorem unique (a : Atom P) : ((batches P).get a).Nodup := by
  rw [batches,BusinessIndex.bucketed_at]
  exact ((NativeSmallBranchTree.unique P).filter _).filter _

private theorem stored {x y : Fin n} {c : Cut n m} (known : c∈cuts (rooted P).tree)
    (same : atom P x=atom P y) (diff : decide (x∈c.below)≠decide (y∈c.below)) : c.id∈(batches P).get (atom P x) := by
  let side := fun u : Fin n => decide (u∈c.below)
  have path := (NativeBranchAtomTrees.spanning P).mp same
  obtain ⟨u,v,prior,⟨i,here,edge,l,r⟩,changes⟩ := NativeBranchGapBills.witness path side diff
  have id := NativeBranchGapBills.charged_edge P known (List.mem_filter.mp here).1 edge changes
  have hereU := (NativeBranchAtomTrees.spanning P).mpr prior
  have hereV := (NativeBranchAtomTrees.spanning P).mpr (Bottleneck.Path.cons ⟨i,here,edge,l,r⟩ (.nil v))
  rw [←id,listed]
  refine ⟨here,?_⟩
  obtain ⟨row,read,_,way⟩ := edge
  obtain rfl := Option.some.inj read
  rcases way with ⟨a,_⟩|⟨a,_⟩
  · rw [a];exact hereU.symm
  · rw [a];exact hereV.symm.trans hereU.symm

theorem diameter {x y : Fin n} (same : atom P x=atom P y) : quote P x y≤(table P).get (atom P x) := by
  classical
  let bank := (batches P).get (atom P x)
  let all := cuts (rooted P).tree
  let take_ := all.filter (fun c => decide (x∈c.below) != decide (y∈c.below))
  have lengths : (all.map (fun c => cross P.edges c x y)).sum=(take_.map (fun c => (P.edges.get c.id).weight)).sum := by
    unfold take_
    induction all with
    | nil => rfl
    | cons c tail ih =>
      rw [List.map_cons,List.sum_cons,ih]
      by_cases eq : decide (x∈c.below)=decide (y∈c.below)
      · rw [show cross P.edges c x y=0 from ite_eq_left eq,zero_add,List.filter_cons_of_neg (by simp [eq])]
      · rw [show cross P.edges c x y=_ from ite_eq_right eq,List.filter_cons_of_pos (by simpa using eq),List.map_cons,List.sum_cons]
  have ids : (take_.map Cut.id).Nodup := by
    have subset : (take_.map Cut.id).Sublist (all.map Cut.id) := List.filter_sublist.map _
    apply (List.Nodup.sublist subset)
    rw [show all.map Cut.id=(rooted P).tree.ids from NativeNamedPreorderCuts.ids_at _]
    exact NativeSpanningIds.separate (rooted P).valid
  have inc : (take_.map Cut.id).toFinset⊆bank.toFinset := by
    intro i hi
    obtain ⟨c,inside,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    obtain ⟨hc,changed⟩ := List.mem_filter.mp inside
    exact List.mem_toFinset.mpr (stored P hc same (by simpa using changed))
  let price := fun i => (P.edges.get i).weight
  have order : (∑i∈(take_.map Cut.id).toFinset,price i)≤∑i∈bank.toFinset,price i :=
    Finset.sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => zero_le)
  rw [List.sum_toFinset _ ids,List.sum_toFinset _ (unique P (atom P x)),List.map_map] at order
  rw [NativeBranchGapDistances.price,lengths,table,show ((_ : Vector _ _).map _).get _=_ from Vector.getElem_map _ _]
  exact order

private theorem width_equal {x y : Fin n} (same : atom P x=atom P y) : (win x).low=(win y).low := by
  have path := (NativeBareComponents.connected P.edges (NativeBranchDispatch.flags P) x y).mp same
  clear same
  induction path with
  | nil => rfl
  | @cons u v z first _ ih =>
    obtain ⟨i,edge,yes⟩ := first
    have small := ((NativeBranchDispatch.internal P edge).mp yes).trans_le
      (max_le_max (NativeBranchWindows.low_le G u) (NativeBranchWindows.low_le G v))
    have eq : NativeBranchCalendarGeometry.radius G u=NativeBranchCalendarGeometry.radius G v := by
      by_contra no
      exact small.not_ge (((G).change edge no).trans (le_mul_of_one_le_left' (by norm_num)))
    have id := (NativeBareComponents.connected P.edges (NativeBranchDispatch.flags P) u v).mpr (.cons ⟨i,edge,yes⟩ (.nil _))
    exact ((NativeBranchWindows.equal_units G (NativeBranchDispatch.region P id).1 eq).1).trans ih

theorem total : (∑a : Atom P,(table P).get a/unit P a)≤2*(n:ℝ≥0) := by
  have each (a : Atom P) : (table P).get a/unit P a≤2*(((batches P).get a).length:ℝ≥0) := by
    let p := representative P a
    have repr : atom P p=a := (NativeRadialSCC.valid _).root a
    have bound (i : Fin m) (inside : i∈(batches P).get a) : (P.edges.get i).weight/unit P a≤2 := by
      obtain ⟨kept,here⟩ := (listed P a i).mp inside
      let l := (P.edges.get i).left
      let r := (P.edges.get i).right
      have inc : Uses P.edges l i r := ⟨_,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
      have marked := (List.mem_filter.mp kept).2
      have id := (NativeBareComponents.connected P.edges (NativeBranchDispatch.flags P) l r).mpr (.cons ⟨i,inc,marked⟩ (.nil _))
      have pay := (NativeBranchDispatch.internal P inc).mp marked
      have left := width_equal P (x:=l) (y:=p) (here.trans repr.symm)
      have right := width_equal P (x:=r) (y:=p) (id.symm.trans (here.trans repr.symm))
      rw [left,right,max_self] at pay
      have positive : 0<(win p).low := zero_le.trans_lt pay
      apply (div_le_iff₀ (div_pos positive (by norm_num : (0:ℝ≥0)<32))).mpr
      change (P.edges.get i).weight≤2*((win p).low/32)
      have cost : (P.edges.get i).weight≤(win p).low/16 := (le_div_iff₀ (by norm_num : (0:ℝ≥0)<16)).mpr (by simpa only [mul_comm] using pay.le)
      exact cost.trans_eq (by ring)
    have read : (table P).get a=(((batches P).get a).map (fun i => (P.edges.get i).weight)).sum := Vector.getElem_map _ a.isLt
    rw [read]
    generalize eq : (batches P).get a=xs at bound ⊢
    clear eq
    induction xs with
    | nil => simp
    | cons i xs ih =>
      have rest := ih (fun j h => bound j (List.mem_cons_of_mem _ h))
      simp only [List.map_cons,List.sum_cons,add_div,List.length_cons,Nat.cast_add,Nat.cast_one]
      exact (add_le_add (bound i List.mem_cons_self) rest).trans_eq (by ring)
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => each a)
  rw [←Finset.mul_sum] at all
  apply all.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  norm_cast
  have raw := NativeGroupedSlots.bucket_mass (fun i => some (atom P (P.edges.get i).left)) (treeRows P)
  exact raw.trans ((List.length_filter_le ..).trans (P.count.trans (Nat.sub_le _ _)))

end UndirectedSSSP.NativeBranchReserves

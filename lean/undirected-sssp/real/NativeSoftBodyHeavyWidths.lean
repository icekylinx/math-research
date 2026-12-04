import NativeSoftBodyHeavyPaths

/-! Allocate a depth counter only in its own heavy chain. A chain's
number of sparse nodes bounds every exit depth on that chain, and all
chains together use at most one depth slot per sparse node. -/
namespace UndirectedSSSP.NativeSoftBodyHeavyWidths
open NativeSoftBodyHeavyPaths (Hook build next origin)
open NativeSoftBodyHeavyRows (Info)
variable (parent : Vector (Fin n) n) (data : Vector (Info n) n)
def widths (tab : Vector (Hook n) n) : Vector Nat n :=
  (BusinessIndex.bucketed (fun i => some (tab.get i).chain) (List.finRange n)).map List.length

theorem total (tab : Vector (Hook n) n) : ((widths tab).toList).sum≤n := by
  let buckets := BusinessIndex.bucketed (fun i => some (tab.get i).chain) (List.finRange n)
  have cost := NativeBucketVolume.bucket_mass (fun i => some (tab.get i).chain) (List.finRange n)
  have same : (widths tab).toList=(List.finRange n).map (fun i => (buckets.get i).length) := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      have hi : i<n := by simpa using h₁
      change ((widths tab).get ⟨i,hi⟩)=_
      rw [show (widths tab).get ⟨i,hi⟩=(buckets.get ⟨i,hi⟩).length from Vector.getElem_map ..]
      simp
  rw [same];exact cost.trans_eq List.length_finRange

private def earlierNodes (tab : Vector (Hook n) n) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun y => (tab.get y).chain=(tab.get x).chain ∧ y≤x

private theorem has (tab : Vector (Hook n) n) (x : Fin n) : x∈earlierNodes tab x := by simp [earlierNodes]

private theorem longer (tab : Vector (Hook n) n) {x y : Fin n} (lt : x<y)
    (same : (tab.get x).chain=(tab.get y).chain) : (earlierNodes tab x).card<(earlierNodes tab y).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro z inside
    obtain ⟨_,eq,early⟩ := Finset.mem_filter.mp inside
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.trans same,early.trans lt.le⟩
  · intro eq
    have member := has tab y
    rw [←eq] at member
    exact lt.not_ge (Finset.mem_filter.mp member).2.2

private theorem inside (top : ∀i,parent.get i≤i) (x : Fin n) :
    let tab := build parent data
    (tab.get x).depth<(earlierNodes tab x).card := by
  let tab := build parent data
  change (tab.get x).depth<(earlierNodes tab x).card
  apply (measure (fun j : Fin n => j.val)).wf.induction x
  intro x ih
  have path := NativeSoftBodyHeavyPaths.path parent data top x
  have nonempty : 0<(earlierNodes tab x).card := Finset.card_pos.mpr ⟨x,has tab x⟩
  by_cases root : parent.get x=x
  · have zero : (tab.get x).depth=0 := (congrArg Hook.depth path).trans (by simp [next,root,origin])
    exact zero ▸ nonempty
  · have past : parent.get x<x := lt_of_le_of_ne (top x) root
    cases winner : (data.get (parent.get x)).heavy with
    | none =>
      have zero : (tab.get x).depth=0 := (congrArg Hook.depth path).trans (by simp [next,root,winner,origin])
      exact zero ▸ nonempty
    | some h =>
      by_cases chosen : h=x
      · have chain : (tab.get (parent.get x)).chain=(tab.get x).chain := ((congrArg Hook.chain path).trans (by simp [next,root,winner,chosen,tab])).symm
        have depth : (tab.get x).depth=(tab.get (parent.get x)).depth+1 := (congrArg Hook.depth path).trans (by simp [next,root,winner,chosen,tab])
        have more := longer tab past chain
        have before := ih _ past
        omega
      · have zero : (tab.get x).depth=0 := (congrArg Hook.depth path).trans (by simp [next,root,winner,chosen])
        exact zero ▸ nonempty

theorem bounded (top : ∀i,parent.get i≤i) (x : Fin n) :
    let tab := build parent data
    (tab.get x).depth<(widths tab).get (tab.get x).chain := by
  let tab := build parent data
  let j := (tab.get x).chain
  let all := (List.finRange n).filter (fun i => decide ((tab.get i).chain=j))
  have eq : (widths tab).get j=all.length := by
    rw [show (widths tab).get j=((BusinessIndex.bucketed (fun i => some (tab.get i).chain) (List.finRange n)).get j).length from Vector.getElem_map ..]
    simp [BusinessIndex.bucketed_at,all]
  have sub : earlierNodes tab x⊆all.toFinset := by
    intro i member
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (Finset.mem_filter.mp member).2.1⟩)
  exact (inside parent data top x).trans_le ((Finset.card_le_card sub).trans (List.toFinset_card_le _)) |>.trans_eq eq.symm

end UndirectedSSSP.NativeSoftBodyHeavyWidths

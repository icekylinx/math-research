import NativeBodyMemory
import NativeCopiedRows
import BusinessIndex

/-! Read each soft body's already sorted native-radius rows, then release its
virtual tickets from stable site buckets. Real callbacks retain their input order.
The traversal compares no real radii outside the existing body radius sorts. -/
noncomputable section
namespace UndirectedSSSP.NativePassiveRoster
open NativeBodyMemory (radius bodyOrder)
open NativeCopiedRows (Copy)
variable {n m c k : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} (g : HardeningPipeline.Geometry es p)

theorem site_rows (j : Fin g.bodyCount) :
    (bodyOrder g j).Perm (((BodyAssembly.bodySites g.owner.get).get j).map fun x => (x,radius g x)) := by
  unfold NativeBodyMemory.bodyOrder NativeBodyMemory.ordered
  rw [SSSP.OrderedGrouping.Costs.sort_correct]
  exact List.mergeSort_perm _ _

theorem row_mem (j : Fin g.bodyCount) (e : Fin n × ℝ) :
    e∈bodyOrder g j ↔ g.owner.get e.1=some j ∧ radius g e.1=e.2 := by
  rw [(site_rows g j).mem_iff]
  rcases e with ⟨x,r⟩
  simp [BodyAssembly.bodySites_mem]

def bins (xs : List (Copy n c)) := BusinessIndex.bucketed
  (fun a : Copy n c => if a.role.role.real then none else some a.site) xs

def batch (xs : List (Copy n c)) (j : Fin g.bodyCount) :=
  let indexed := bins xs
  (bodyOrder g j).flatMap fun e => indexed.get e.1

def fixed (a : Copy n c) : Bool := a.role.role.real || (g.owner.get a.site).isNone

def arrange (xs : List (Copy n c)) :=
  let indexed := bins xs
  xs.filter (fixed g) ++ (List.finRange g.bodyCount).flatMap fun j =>
    (bodyOrder g j).flatMap fun e => indexed.get e.1

theorem in_bin (xs : List (Copy n c)) (x : Fin n) (a : Copy n c) :
    a∈(bins xs).get x ↔ a∈xs ∧ a.role.role.real=false ∧ a.site=x := by
  cases h : a.role.role.real <;> simp [bins,BusinessIndex.bucketed_at,h]

theorem in_batch (xs : List (Copy n c)) (j : Fin g.bodyCount) (a : Copy n c) :
    a∈batch g xs j ↔ a∈xs ∧ a.role.role.real=false ∧ g.owner.get a.site=some j := by
  constructor
  · intro h
    obtain ⟨e,hj,ha⟩ := List.mem_flatMap.mp h
    obtain ⟨mem,bit,site⟩ := (in_bin xs e.1 a).mp ha
    exact ⟨mem,bit,site ▸ ((row_mem g j e).mp hj).1⟩
  · rintro ⟨mem,bit,owner⟩
    exact List.mem_flatMap.mpr ⟨(a.site,radius g a.site),(row_mem ..).mpr ⟨owner,rfl⟩,
      (in_bin ..).mpr ⟨mem,bit,rfl⟩⟩

theorem members (xs : List (Copy n c)) (a : Copy n c) : a∈arrange g xs ↔ a∈xs := by
  change a∈xs.filter (fixed g) ++ (List.finRange g.bodyCount).flatMap (batch g xs) ↔ _
  simp only [List.mem_append,List.mem_filter,List.mem_flatMap,List.mem_finRange,true_and,in_batch]
  constructor
  · rintro (⟨h,_⟩ | ⟨_,h,_,_⟩) <;> exact h
  · intro h
    cases bit : a.role.role.real <;> cases body : g.owner.get a.site <;>
      simp [fixed,bit,body,h]

def Before (a b : Copy n c) : Prop := ∀ j : Fin g.bodyCount, g.owner.get a.site=some j →
    g.owner.get b.site=some j → a.role.role.real=false → b.role.role.real=false →
    radius g a.site≤radius g b.site

theorem batch_order (xs : List (Copy n c)) (j : Fin g.bodyCount) :
    (batch g xs j).Pairwise (Before g) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro e _
    apply (List.pairwise_of_forall (R := fun _ _ => True) (fun _ _ => trivial)).imp_of_mem
    intro a b ha hb _
    obtain ⟨_,_,ea⟩ := (in_bin xs _ a).mp ha
    obtain ⟨_,_,eb⟩ := (in_bin xs _ b).mp hb
    intro _ _ _ _ _
    rw [ea,eb]
  · apply (NativeBodyMemory.bodyOrder_sorted g j).imp_of_mem
    intro x y hx hy le a ha b hb
    obtain ⟨_,_,ea⟩ := (in_bin xs _ a).mp ha
    obtain ⟨_,_,eb⟩ := (in_bin xs _ b).mp hb
    intro _ _ _ _ _
    rwa [ea,eb,((row_mem g j x).mp hx).2,((row_mem g j y).mp hy).2]

private theorem fixed_first {a : Copy n c} (h : fixed g a=true) (b : Copy n c) : Before g a b := by
  intro j owned _ virtual _
  simp [fixed,owned,virtual] at h

theorem order (xs : List (Copy n c)) : (arrange g xs).Pairwise (Before g) := by
  change (xs.filter (fixed g) ++ (List.finRange g.bodyCount).flatMap (batch g xs)).Pairwise _
  apply List.pairwise_append.mpr
  refine ⟨?_,?_,?_⟩
  · apply (List.pairwise_of_forall (R := fun _ _ => True) (fun _ _ => trivial)).imp_of_mem
    intro x y hx _ _
    exact fixed_first g (List.mem_filter.mp hx).2 y
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun j _ => batch_order g xs j,?_⟩
    apply (List.nodup_finRange g.bodyCount).imp
    intro i j ne a ha b hb h ownA ownB _ _
    have ai := ((in_batch g xs i a).mp ha).2.2
    have bj := ((in_batch g xs j b).mp hb).2.2
    exact (ne (Option.some.inj ((ai.symm.trans ownA).trans (ownB.symm.trans bj)))).elim
  · intro a ha b _
    exact fixed_first g (List.mem_filter.mp ha).2 b

end UndirectedSSSP.NativePassiveRoster

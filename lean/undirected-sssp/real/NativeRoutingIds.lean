import NativeIntegerRouting
import NativeReportIndex

/-! Concrete two-lane addresses for the pre- and post-bucket requests.
Numbered input occurrences remain distinct even when their rows coincide. -/
namespace UndirectedSSSP.NativeRoutingIds
open NativeIntegerRouting (Request asks queries)
open NativeBucketQueries (Ask)
variable {n b d k : Nat} {I : Type*}

def slot (x : Fin d × Bool) : Fin (d+d) := if x.2 then x.1.natAdd d else x.1.castAdd d

theorem slot_injective : Function.Injective (slot (d:=d)) := by
  rintro ⟨i,a⟩ ⟨j,z⟩ eq
  have same := congrArg Fin.val eq
  cases a <;> cases z
  · have ij : i=j := Fin.ext (by simpa [slot] using same)
    subst j; rfl
  · simp only [slot,Bool.false_eq_true,ite_false,ite_true,Fin.val_castAdd,Fin.val_natAdd] at same
    omega
  · simp only [slot,Bool.false_eq_true,ite_false,ite_true,Fin.val_castAdd,Fin.val_natAdd] at same
    omega
  · have ij : i=j := Fin.ext (by simpa [slot] using same)
    subst j; rfl

theorem ask_origin (idx : NativeForestLCA.Index n k) (r : Request n (Fin d))
    (a : Ask n b (Fin d × Bool)) (mem : a∈asks idx r) : a.id.1=r.id := by
  unfold asks at mem
  split at mem
  · cases mem
  · split at mem
    · obtain rfl := List.mem_singleton.mp mem; rfl
    · rcases List.mem_cons.mp mem with rfl|other
      · rfl
      · obtain rfl := List.mem_singleton.mp other; rfl

theorem ask_unique (idx : NativeForestLCA.Index n k) (r : Request n (Fin d)) :
    ((asks (b:=b) idx r).map (fun a => slot a.id)).Nodup := by
  unfold asks
  split
  · simp
  · split
    · simp
    · simp only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_singleton,List.not_mem_nil,not_false_eq_true,
        List.nodup_nil,and_true]
      intro eq
      have same := slot_injective eq
      have flags := congrArg Prod.snd same
      cases flags

theorem unique (rows : List (NativeMergeHierarchy.Link n I (Fin b))) (rs : List (Request n (Fin d)))
    (numbered : (rs.map Request.id).Nodup) :
    ((queries rows rs).map (fun a => slot a.id)).Nodup := by
  rw [queries,List.map_flatMap]
  apply List.nodup_flatMap.mpr
  constructor
  · intro r _
    exact ask_unique _ r
  · have distinct : rs.Pairwise (fun a z => a.id≠z.id) := List.pairwise_map.mp numbered
    apply distinct.imp
    intro r z different
    apply List.disjoint_left.mpr
    intro s left right
    obtain ⟨a,used,atA⟩ := List.mem_map.mp left
    obtain ⟨c,usedC,atC⟩ := List.mem_map.mp right
    have same := congrArg Prod.fst (slot_injective (atA.trans atC.symm))
    exact different ((ask_origin _ r a used).symm.trans (same.trans (ask_origin _ z c usedC)))

def build (rows : List (NativeMergeHierarchy.Link n I (Fin b))) (rs : List (Request n (Fin d))) :=
  NativeReportIndex.build slot rows (queries rows rs)

theorem read (rows : List (NativeMergeHierarchy.Link n I (Fin b))) (rs : List (Request n (Fin d)))
    (numbered : (rs.map Request.id).Nodup) (a : Ask n b (Fin d × Bool)) (present : a∈queries rows rs) :
    (build rows rs).get (slot a.id)=some
      (NativeBucketReceipts.representative rows (queries rows rs) a.cut.val a.tail,
       NativeBucketReceipts.representative rows (queries rows rs) a.cut.val a.head) :=
  NativeReportIndex.read slot rows (queries rows rs) (unique rows rs numbered) a present

end UndirectedSSSP.NativeRoutingIds

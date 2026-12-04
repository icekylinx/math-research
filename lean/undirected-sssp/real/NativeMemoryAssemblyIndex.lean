import NativeMemoryIndexedParents

/-! The actual sorted virtual-node assembly yields an indexed parent
array whose roots point to themselves and whose other parents have
strictly earlier physical ordinals. No independent parent-shape premise
is needed for the shared ancestor search. -/

noncomputable section
set_option maxHeartbeats 2100000
namespace UndirectedSSSP.NativeMemoryAssemblyIndex
open NativeVirtualParents (Node Times assemble Correct)
open AffordablePlacement (Container)
variable {g : MarkTree.Tree ℝ}
variable (times : Times g) (sites : List (Container g))
local notation "a" => assemble times sites

def source : Vector (Node g×Option (Node g)) (a).parents.rows.length :=
  ⟨(a).parents.rows.toArray,by simp⟩

theorem strict : StrictMono (NativeMemoryIndexedParents.keys (source times sites)).get := by
  have ordered : (a).parents.rows.Pairwise (fun x y => x.1.enter<y.1.enter) := by
    have all := NativeVirtualParents.assemble_order times sites
    rw [←NativeVirtualParents.assemble_rows] at all
    exact (List.pairwise_map (f:=Prod.fst) (R:=fun x y : Node g => x.enter<y.enter)).mp all
  intro i j early
  have li : (NativeMemoryIndexedParents.keys (source times sites)).get i=((source times sites).get i).1.enter :=
    Vector.getElem_map ..
  have lj : (NativeMemoryIndexedParents.keys (source times sites)).get j=((source times sites).get j).1.enter :=
    Vector.getElem_map ..
  rw [li,lj]
  exact List.pairwise_iff_getElem.mp ordered i.val j.val i.isLt j.isLt early

theorem row (i : Fin (a).parents.rows.length) : (source times sites).get i∈(a).parents.rows :=
  List.mem_iff_getElem.mpr ⟨i.val,i.isLt,rfl⟩

theorem occurs (i : Fin (a).parents.rows.length) : ((source times sites).get i).1∈(a).nodes := by
  rw [←NativeVirtualParents.assemble_rows]
  exact List.mem_map.mpr ⟨_,row times sites i,rfl⟩

theorem correct (i : Fin (a).parents.rows.length) :
    Correct (a).nodes ((source times sites).get i).1 ((source times sites).get i).2 := by
  obtain ⟨p,listed,good⟩ := NativeVirtualParents.assemble_parent times sites _ (occurs times sites i)
  have unique := List.inj_on_of_nodup_map (NativeVirtualParents.assemble_distinct times sites)
    (row times sites i) listed rfl
  have eq := congrArg Prod.snd unique
  rw [eq]
  exact good

theorem locate (p : Node g) (member : p∈(a).nodes) :
    ∃i : Fin (a).parents.rows.length,((source times sites).get i).1=p := by
  rw [←NativeVirtualParents.assemble_rows] at member
  obtain ⟨pair,inside,id⟩ := List.mem_map.mp member
  obtain ⟨i,hi,at_⟩ := List.mem_iff_getElem.mp inside
  exact ⟨⟨i,hi⟩,congrArg Prod.fst at_ |>.trans id⟩

def build := NativeMemoryIndexedParents.build (source times sites)

theorem before (i : Fin (a).parents.rows.length) : ((build times sites).pointers.get i).val≤i.val := by
  cases parent : ((source times sites).get i).2 with
  | none =>
    have fixed := NativeMemoryIndexedParents.root (source times sites) i parent
    exact (congrArg Fin.val fixed).le
  | some p =>
    have good := correct times sites i
    rw [parent] at good
    obtain ⟨j,atJ⟩ := locate times sites p good.1
    have edge : ((source times sites).get i).2=some ((source times sites).get j).1 := parent.trans (congrArg some atJ.symm)
    have pointer := NativeMemoryIndexedParents.parent (source times sites) (strict times sites) i j edge
    change ((NativeMemoryIndexedParents.build (source times sites)).pointers.get i).val≤i.val
    rw [pointer]
    by_contra! contrary
    have order := strict times sites contrary
    have li : (NativeMemoryIndexedParents.keys (source times sites)).get i=((source times sites).get i).1.enter :=
      Vector.getElem_map ..
    have lj : (NativeMemoryIndexedParents.keys (source times sites)).get j=((source times sites).get j).1.enter :=
      Vector.getElem_map ..
    rw [li,lj,atJ] at order
    exact (lt_asymm order good.2.1.1)

theorem work : (build times sites).comparisons≤(a).parents.rows.length*(Accounting.bits (a).parents.rows.length+1) :=
  NativeMemoryIndexedParents.work (source times sites)

end UndirectedSSSP.NativeMemoryAssemblyIndex

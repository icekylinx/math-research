import NativeCenterMask
import NativeAtomBlock

/-! Dense numbering from the cached active-center bitmap, before any
merge tree is computed. Two linear passes publish the forward and reverse
tables; all following endpoint lookups read the same table. -/
noncomputable section
namespace UndirectedSSSP.NativeAtomActiveBlock
open NativeLocalCenters (number decode Point center stub)
variable {n : Nat}

def enabled (bits : Vector Bool n) (i : Fin (n+n)) := NativeCenterMask.flag bits (decode i)
def members (bits : Vector Bool n) := (List.finRange (n+n)).filter (enabled bits)
def names (bits : Vector Bool n) := (members bits).toArray.toVector

theorem read (bits : Vector Bool n) (i : Fin (members bits).length) :
    (names bits).get i=(members bits).get i := by simp [names,Vector.get]

theorem occurs (bits : Vector Bool n) (x : Point n) :
    number x∈members bits ↔ NativeCenterMask.flag bits x=true := by
  simp [members,enabled]

def build (bits : Vector Bool n) (anchor : Fin n) : NativeAtomBlock.Block (n+n) :=
  let xs := members bits
  let ids := names bits
  let back := NativeMergePointers.scatter (List.ofFn fun i : Fin xs.length => (ids.get i,i))
  { size := xs.length
    positive := List.length_pos_of_mem ((occurs bits (stub anchor)).mpr rfl)
    names := ids
    rank := fun x => ((back.get x).map Fin.val).getD 0
    inverse := fun i => by
      have stored : back.get (ids.get i)=some i := by
        apply NativeMergePointers.scatter_read
        · exact List.mem_ofFn.mpr ⟨i,rfl⟩
        · intro j mem
          obtain ⟨k,eq⟩ := List.mem_ofFn.mp mem
          obtain ⟨same,rfl⟩ := Prod.mk.inj eq
          change (names bits).get k=(names bits).get i at same
          rw [read,read] at same
          exact ((List.nodup_finRange _).filter _).get_inj_iff.mp same
      rw [stored]
      rfl }

theorem named (bits : Vector Bool n) (a : Fin n) : (build bits a).names.toList=members bits := by
  simp [build,names]

theorem work (bits : Vector Bool n) (a : Fin n) :
    (List.finRange (n+n)).length=n+n ∧
    (List.ofFn fun i : Fin (members bits).length => ((names bits).get i,i)).length≤n+n ∧
    (build bits a).size≤n+n := by
  have bound : (members bits).length≤n+n := (List.length_filter_le ..).trans_eq List.length_finRange
  exact ⟨List.length_finRange,by simpa only [List.length_ofFn] using bound,bound⟩

end UndirectedSSSP.NativeAtomActiveBlock

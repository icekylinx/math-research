import NativeLeafBlocks

/-! A local atom roster is a view into the stored shared leaf directory.
Its reverse lookup is a constant-time closure over the global table;
constructing a stub never rebuilds its atom's roster. -/
noncomputable section
namespace UndirectedSSSP.NativeAtomBlock
open NativeMergeHierarchy (Tree State Valid)
variable {N : Nat} {I W : Type*}

theorem get_list {A : Type*} {k : Nat} (v : Vector A k) (i : Fin k) : v.get i=v.toList[i.val] := by
  rcases v with ⟨xs,size⟩
  subst k
  rfl

structure Block (N : Nat) where
  size : Nat
  positive : 0<size
  names : Vector (Fin N) size
  rank : Fin N → Nat
  inverse : ∀i,rank (names.get i)=i.val

def Block.index (b : Block N) (x : Fin N) : Fin b.size :=
  ⟨min (b.rank x) (b.size-1),by have := b.positive;omega⟩

theorem Block.index_name (b : Block N) (i : Fin b.size) : b.index (b.names.get i)=i := by
  apply Fin.ext
  simp only [Block.index,b.inverse]
  omega

theorem Block.lookup (b : Block N) (x : Fin N) (present : x∈b.names.toList) : b.names.get (b.index x)=x := by
  obtain ⟨i,inside,atX⟩ := List.mem_iff_getElem.mp present
  let j : Fin b.size := ⟨i,by simpa using inside⟩
  have named : b.names.get j=x := (get_list b.names j).trans atX
  rw [←named,b.index_name]

theorem nonempty (t : Tree N I W) : 0<t.leaves.length := by
  induction t with
  | leaf => exact Nat.zero_lt_one
  | join l e r il ir => simp only [Tree.leaves,List.length_append];omega

def names {s : State N I W} (index : NativeLeafBlocks.Compiled s) (r : Fin N) :
    Vector (Fin N) (index.data.get r).size := ⟨index.data.get r,rfl⟩

def rank {s : State N I W} (index : NativeLeafBlocks.Compiled s) (x : Fin N) :=
  ((index.back.get x).map (fun i => i.2.val)).getD 0

theorem rank_at {s : State N I W} (index : NativeLeafBlocks.Compiled s) (valid : Valid s)
    (r : Fin N) (i : Fin (index.data.get r).size) : rank index ((names index r).get i)=i.val := by
  have read := index.read valid ⟨r,i⟩
  change index.back.get ((names index r).get i)=some ⟨r,i⟩ at read
  rw [rank,read]
  rfl

theorem names_at {s : State N I W} (index : NativeLeafBlocks.Compiled s) (r : Fin N) (t : Tree N I W)
    (read : s.trees.get r=some t) : (names index r).toList=t.leaves := by
  change (index.data.get r).toList=t.leaves
  rw [index.proper,NativeLeafBlocks.arrays_at,read]
  simp

def build {s : State N I W} (index : NativeLeafBlocks.Compiled s) (valid : Valid s)
    (r : Fin N) (t : Tree N I W) (read : s.trees.get r=some t) : Block N :=
  { size := (index.data.get r).size
    positive := by
      have exact_ := congrArg List.length (names_at index r t read)
      simp only [Vector.length_toList] at exact_
      rw [exact_]
      exact nonempty t
    names := names index r
    rank := rank index
    inverse := rank_at index valid r }

theorem exact {s : State N I W} (index : NativeLeafBlocks.Compiled s) (valid : Valid s)
    (r : Fin N) (t : Tree N I W) (read : s.trees.get r=some t) :
    (build index valid r t read).names.toList=t.leaves := names_at index r t read

end UndirectedSSSP.NativeAtomBlock

import NativeForestVolume
import NativeMergePointers

/-! One shared root/offset table for all physical leaves of a native
forest. Every atom keeps only its own dense leaf array, while all reverse
queries use the same global table. -/
noncomputable section
namespace UndirectedSSSP.NativeLeafBlocks
open NativeMergeHierarchy (State Valid Tree owns)
open scoped BigOperators
variable {n : Nat} {I W : Type*}

abbrev Data (n : Nat) := Vector (Array (Fin n)) n

def arrays (s : State n I W) : Data n := s.trees.map (fun t => t.elim #[] (fun t => t.leaves.toArray))

theorem arrays_at (s : State n I W) (r : Fin n) :
    (arrays s).get r=(s.trees.get r).elim #[] (fun t => t.leaves.toArray) := Vector.getElem_map _ r.isLt

theorem member (s : State n I W) (r x : Fin n) : x∈(arrays s).get r ↔ owns s r x := by
  rw [arrays_at]
  cases atRoot : s.trees.get r <;> simp [owns,atRoot]

theorem unique (s : State n I W) (valid : Valid s) (r : Fin n) : ((arrays s).get r).toList.Nodup := by
  rw [arrays_at]
  cases atRoot : s.trees.get r with
  | none => simp
  | some t => simpa using valid.unique r t atRoot

abbrev Label (data : Data n) := (r : Fin n) × Fin (data.get r).size

def name (data : Data n) (i : Label data) : Fin n := (data.get i.1)[i.2.val]

theorem named (s : State n I W) (i : Label (arrays s)) : owns s i.1 (name (arrays s) i) :=
  (member s i.1 _).mp (Array.getElem_mem i.2.isLt)

theorem injective (s : State n I W) (valid : Valid s) : Function.Injective (name (arrays s)) := by
  rintro ⟨p,i⟩ ⟨q,j⟩ eq
  have left := (valid.cells p _).mp (named s ⟨p,i⟩)
  have right := (valid.cells q _).mp (named s ⟨q,j⟩)
  have same : p=q := left.symm.trans ((congrArg (fun x => (RankedUnionFind.path s.uf.raw s.uf.valid x).root) eq).trans right)
  subst q
  have atList : ((arrays s).get p).toList[i.val]=((arrays s).get p).toList[j.val] := by
    rw [Array.getElem_toList,Array.getElem_toList]
    exact eq
  have indices : i=j := Fin.ext ((unique s valid p).getElem_inj_iff.mp atList)
  subst j
  rfl

def labels (data : Data n) : List (Label data) :=
  (List.finRange n).flatMap (fun r => (List.finRange (data.get r).size).map (fun i => ⟨r,i⟩))

theorem listed (data : Data n) (i : Label data) : i∈labels data :=
  List.mem_flatMap.mpr ⟨i.1,List.mem_finRange _,List.mem_map.mpr ⟨i.2,List.mem_finRange _,rfl⟩⟩

def inverse (data : Data n) : Vector (Option (Label data)) n :=
  NativeMergePointers.scatter ((labels data).map (fun i => (name data i,i)))

theorem read (s : State n I W) (valid : Valid s) (i : Label (arrays s)) :
    (inverse (arrays s)).get (name (arrays s) i)=some i := by
  apply NativeMergePointers.scatter_read
  · exact List.mem_map.mpr ⟨i,listed _ i,rfl⟩
  · intro j seen
    obtain ⟨k,_,eq⟩ := List.mem_map.mp seen
    have same := injective s valid (congrArg Prod.fst eq)
    exact (congrArg Prod.snd eq).symm.trans same

theorem covers (s : State n I W) (valid : Valid s) (x : Fin n) :
    ∃i : Label (arrays s),(inverse (arrays s)).get x=some i ∧ name (arrays s) i=x := by
  have own := (valid.cells (RankedUnionFind.path s.uf.raw s.uf.valid x).root x).mpr rfl
  have inside := (member s _ x).mpr own
  obtain ⟨j,bound,atX⟩ := Array.mem_iff_getElem.mp inside
  let i : Label (arrays s) := ⟨(RankedUnionFind.path s.uf.raw s.uf.valid x).root,⟨j,bound⟩⟩
  have exact_ : name (arrays s) i=x := atX
  exact ⟨i,by rw [←exact_];exact read s valid i,exact_⟩

theorem flatten (s : State n I W) :
    (List.finRange n).flatMap (fun r => ((arrays s).get r).toList)=(NativeMergeHierarchy.forest s).flatMap Tree.leaves := by
  have loop (rs : List (Fin n)) : rs.flatMap (fun r => ((arrays s).get r).toList)=
      (rs.filterMap s.trees.get).flatMap Tree.leaves := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      rw [List.flatMap_cons,arrays_at]
      cases atRoot : s.trees.get r <;> simp [ih,atRoot]
  exact loop _

theorem cells (s : State n I W) (valid : Valid s) : (∑r : Fin n,((arrays s).get r).size)=n := by
  have eq := congrArg List.length (flatten s)
  rw [(NativeForestVolume.all_names s valid).length_eq,List.length_finRange] at eq
  simp only [List.length_flatMap,Array.length_toList] at eq
  rwa [←List.sum_toFinset _ (List.nodup_finRange n),List.toFinset_finRange] at eq

theorem count (s : State n I W) (valid : Valid s) : (labels (arrays s)).length=n := by
  simp only [labels,List.length_flatMap,List.length_map,List.length_finRange]
  rw [←List.sum_toFinset _ (List.nodup_finRange n),List.toFinset_finRange]
  exact cells s valid

structure Compiled (s : State n I W) where
  data : Data n
  back : Vector (Option (Label data)) n
  proper : data=arrays s
  exact : back=inverse data

def build (s : State n I W) : Compiled s := let data := arrays s;⟨data,inverse data,rfl,rfl⟩

theorem Compiled.read {s : State n I W} (index : Compiled s) (valid : Valid s) (i : Label index.data) :
    index.back.get (name index.data i)=some i := by
  rcases index with ⟨data,back,proper,exact_⟩
  subst data
  subst back
  exact NativeLeafBlocks.read s valid i

theorem Compiled.covers {s : State n I W} (index : Compiled s) (valid : Valid s) (x : Fin n) :
    ∃i : Label index.data,index.back.get x=some i ∧ name index.data i=x := by
  rcases index with ⟨data,back,proper,exact_⟩
  subst data
  subst back
  exact NativeLeafBlocks.covers s valid x

theorem Compiled.named {s : State n I W} (index : Compiled s) (i : Label index.data) :
    owns s i.1 (name index.data i) := by
  rcases index with ⟨data,back,proper,exact_⟩
  subst data
  exact NativeLeafBlocks.named s i

end UndirectedSSSP.NativeLeafBlocks

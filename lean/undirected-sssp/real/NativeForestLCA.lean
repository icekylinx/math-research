import NativeMergePointers
import NativeForestVolume

/-! One shared original-name address array for a forest of integer merge
trees. Each root has a linear Euler table. A pair in different roots is
reported explicitly; no arbitrary finite height is substituted. -/
namespace UndirectedSSSP.NativeForestLCA
open NativeMergeHierarchy (Tree State)
open NativeMergeLCA (shape name)
open NativeClockLCA (offset)
open MarkTree (Site)
open scoped BigOperators
variable {n k : Nat} {I : Type*}

def names (ts : Vector (Tree n I Nat) k) := (List.finRange k).flatMap (fun i => (ts.get i).leaves)

def entries (ts : Vector (Tree n I Nat) k) : List (Fin n × (Fin k × Nat)) :=
  (List.finRange k).flatMap (fun i => (NativeMergePointers.walk (ts.get i) 0 []).entries.map
    (fun e => (e.1,(i,e.2))))

theorem entry_exact (ts : Vector (Tree n I Nat) k) (x : Fin n) (a : Fin k × Nat) :
    (x,a)∈entries ts ↔ ∃ i,∃u : Site (shape (ts.get i)),name (ts.get i) u=x ∧ a=(i,offset u) := by
  constructor
  · intro found
    obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp found
    obtain ⟨⟨y,j⟩,seen,eq⟩ := List.mem_map.mp mem
    obtain ⟨same,atA⟩ := Prod.mk.inj eq
    dsimp only at same atA
    subst y
    obtain ⟨u,named,atU⟩ := ((NativeMergePointers.entries (ts.get i) 0 [] x j).mp seen).resolve_right (by simp)
    exact ⟨i,u,named,atA.symm.trans (congrArg (Prod.mk i) (by simpa using atU.symm))⟩
  · rintro ⟨i,u,named,rfl⟩
    apply List.mem_flatMap.mpr
    refine ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨(x,offset u),?_,rfl⟩⟩
    exact (NativeMergePointers.entries _ 0 [] x (offset u)).mpr (.inl ⟨u,named,by omega⟩)

theorem local_unique (ts : Vector (Tree n I Nat) k) (unique : (names ts).Nodup) (i : Fin k) :
    (ts.get i).leaves.Nodup := (List.nodup_flatMap.mp unique).1 i (List.mem_finRange _)

theorem separate (ts : Vector (Tree n I Nat) k) (unique : (names ts).Nodup) {i j : Fin k} {x : Fin n}
    (left : x∈(ts.get i).leaves) (right : x∈(ts.get j).leaves) : i=j := by
  have disjoint := (List.nodup_flatMap.mp unique).2
  have apart {i j : Fin k} (less : i<j) : List.Disjoint (ts.get i).leaves (ts.get j).leaves := by
    have separation := disjoint.rel_getElem_of_lt (i:=i.val) (j:=j.val) (by simp) (by simp) less
    simpa using separation
  rcases lt_trichotomy i j with less|same|more
  · exact (List.disjoint_left.mp (apart less) left right).elim
  · exact same
  · exact (List.disjoint_left.mp (apart more) right left).elim

structure Index (n k : Nat) where
  roots : Vector NativeMergeLCA.Index k
  place : Vector (Option (Fin k × Nat)) n

def prepare (ts : Vector (Tree n I Nat) k) : Index n k :=
  ⟨ts.map NativeMergeLCA.prepare,NativeMergePointers.scatter (entries ts)⟩

theorem pointer (ts : Vector (Tree n I Nat) k) (unique : (names ts).Nodup) (i : Fin k) (u : Site (shape (ts.get i))) :
    (prepare ts).place.get (name (ts.get i) u)=some (i,offset u) := by
  apply NativeMergePointers.scatter_read
  · exact (entry_exact ts _ _).mpr ⟨i,u,rfl,rfl⟩
  · intro a seen
    obtain ⟨j,v,same,rfl⟩ := (entry_exact ts _ a).mp seen
    have ij : i=j := separate ts unique (NativeMergePointers.name_mem _ u)
      (same ▸ NativeMergePointers.name_mem _ v)
    subst j
    obtain rfl := NativeMergePointers.name_unique (ts.get i) (local_unique ts unique i) same
    rfl

def query (idx : Index n k) (x y : Fin n) : Option Nat :=
  match idx.place.get x,idx.place.get y with
  | some (i,a),some (j,b) => if i=j then some (NativeMergeLCA.query (idx.roots.get i) a b) else none
  | _,_ => none

theorem same_root (ts : Vector (Tree n I Nat) k) (unique : (names ts).Nodup) (i : Fin k)
    (u v : Site (shape (ts.get i))) :
    query (prepare ts) (name (ts.get i) u) (name (ts.get i) v)=
      some (NativeMergeLCA.key (ts.get i) (NativeVirtualRosters.lca u v)) := by
  unfold query
  rw [pointer ts unique i u,pointer ts unique i v]
  dsimp only
  rw [ite_eq_left rfl]
  have atRoot : (prepare ts).roots.get i=NativeMergeLCA.prepare (ts.get i) := Vector.getElem_map ..
  rw [atRoot,NativeMergeLCA.exact]

theorem different_roots (ts : Vector (Tree n I Nat) k) (unique : (names ts).Nodup) (i j : Fin k) (different : i≠j)
    (u : Site (shape (ts.get i))) (v : Site (shape (ts.get j))) :
    query (prepare ts) (name (ts.get i) u) (name (ts.get j) v)=none := by
  unfold query
  rw [pointer ts unique i u,pointer ts unique j v]
  exact ite_eq_right different

theorem covers (ts : Vector (Tree n I Nat) k) (cover : ∀x : Fin n,x∈names ts) (x : Fin n) :
    ∃ i,∃u : Site (shape (ts.get i)),name (ts.get i) u=x := by
  obtain ⟨i,_,inside⟩ := List.mem_flatMap.mp (cover x)
  obtain ⟨u,eq⟩ := NativeMergePointers.name_surj _ inside
  exact ⟨i,u,eq⟩

theorem setup (ts : Vector (Tree n I Nat) k) (partition : (names ts).Perm (List.finRange n)) :
    (∑i : Fin k,((prepare ts).roots.get i).data.size)+3*k=4*n ∧
      (∑i : Fin k,RMQSize.setupCells ((prepare ts).roots.get i).data.size)≤160*n := by
  have volume : (∑i : Fin k,(ts.get i).leaves.length)=n := by
    have eq := partition.length_eq
    simp only [names,List.length_flatMap,List.length_finRange] at eq
    rwa [←List.sum_toFinset _ (List.nodup_finRange k),List.toFinset_finRange] at eq
  have one (i : Fin k) : ((prepare ts).roots.get i).data.size+3=4*(ts.get i).leaves.length ∧
      RMQSize.setupCells ((prepare ts).roots.get i).data.size≤160*(ts.get i).leaves.length := by
    have atRoot : (prepare ts).roots.get i=NativeMergeLCA.prepare (ts.get i) := Vector.getElem_map ..
    rw [atRoot]
    exact NativeMergeLCA.setup _
  constructor
  · have count := Finset.sum_congr (show (Finset.univ : Finset (Fin k))=Finset.univ from rfl) (fun i _ => (one i).1)
    simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,←Finset.mul_sum,volume,Nat.mul_comm k 3] using count
  · have count := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (one i).2)
    simpa only [←Finset.mul_sum,volume] using count

def trees (s : State n I Nat) : Vector (Tree n I Nat) (NativeMergeHierarchy.forest s).length :=
  ⟨(NativeMergeHierarchy.forest s).toArray,List.size_toArray⟩

theorem trees_names (s : State n I Nat) : names (trees s)=(NativeMergeHierarchy.forest s).flatMap Tree.leaves := by
  have listed : (List.finRange (NativeMergeHierarchy.forest s).length).map (trees s).get=NativeMergeHierarchy.forest s := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [trees,Vector.get]
  have flat := congrArg (List.flatMap Tree.leaves) listed
  simpa only [List.flatMap_map,names] using flat

theorem partition (s : State n I Nat) (good : NativeMergeHierarchy.Valid s) :
    (names (trees s)).Perm (List.finRange n) := by
  rw [trees_names]
  exact NativeForestVolume.all_names s good

end UndirectedSSSP.NativeForestLCA

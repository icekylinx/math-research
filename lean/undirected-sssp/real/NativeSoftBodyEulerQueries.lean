import NativeSoftBodyEulerWords

/-! A root-local numeric interval and owner index. Its two public lookups
take only integer coordinates. The semantic site is used in their proofs. -/
namespace UndirectedSSSP.NativeSoftBodyEulerQueries
open NativeSoftBodyEulerWords (Word Layout name)
open NativeClockLCA (size offset visit)
open NativeVirtualRosters (lca)
open NativeOldFibers (leaves)
open MarkTree (Site)
open AffordablePlacement (Container)
open RangeMin (Attains)
open OrderedCuts (rank)

private def read (data : Array (Word×Int)) (i : Nat) := data[i]?.getD default
private def depth (data : Array (Word×Int)) (i : Nat) := (read data i).2

structure Index where
  samples : Array (Word×Int)
  byRank : Array Word
  ranges : EulerRMQ.Index samples.size (RMQSize.size samples.size)

def build (g : MarkTree.Tree ℝ) : Index :=
  let shape := NativeSoftBodyEulerWords.prepare g
  let data := (NativeSoftBodyEulerWords.emit shape 0 0 0 []).toArray
  ⟨data,(NativeSoftBodyEulerWords.leaves shape 0 0 []).toArray,
    EulerRMQ.build (depth data) data.size (RMQSize.size data.size)⟩

def query (idx : Index) (i j : Nat) : Word :=
  (read idx.samples (EulerRMQ.query (depth idx.samples) idx.ranges (min i j) (max i j))).1

def leaf (idx : Index) (i : Nat) : Word := idx.byRank[i]?.getD default

private theorem array_size (g : MarkTree.Tree ℝ) : (build g).samples.size=size g := by
  simp [build,NativeSoftBodyEulerWords.emit_exact,NativeClockLCA.length]

private theorem array_read (g : MarkTree.Tree ℝ) (i : Nat) (ok : i<size g) :
    read (build g).samples i=visit g (name 0 0) 0 i := by
  have fits : i<(build g).samples.size := by rwa [array_size]
  simp only [read,Array.getElem?_eq_getElem fits,Option.getD_some]
  simpa only [build,NativeSoftBodyEulerWords.emit_exact,List.append_nil,List.getElem_toArray] using
    NativeClockLCA.entries_get g (name 0 0) 0 i ok

theorem query_exact {g : MarkTree.Tree ℝ} (x y : Site g) :
    query (build g) (offset x) (offset y)=name 0 0 (lca x y) := by
  let data := (build g).samples
  let lo := min (offset x) (offset y)
  let hi := max (offset x) (offset y)
  have ds : data.size=size g := array_size g
  have valid : hi<data.size := ds ▸ max_lt (NativeClockLCA.offset_lt x) (NativeClockLCA.offset_lt y)
  have move : SignBlocks.UnitSteps (depth data) data.size := by
    intro i h
    have next : i+1<size g := ds ▸ h
    simpa only [depth,data,array_read g i (by omega : i<size g),array_read g (i+1) next] using
      NativeClockLCA.unit_steps g (name 0 0) 0 i next
  let z := EulerRMQ.query (depth data) (EulerRMQ.build (depth data) data.size (RMQSize.size data.size)) lo hi
  have best : Attains (depth data) lo (hi+1) z :=
    (RMQSize.index _ _ _ _ move ((min_le_left ..).trans (le_max_left ..)) valid).1
  have fits : z<size g := by have := best.2.1; omega
  change (read data z).1=_
  rw [array_read g z fits]
  apply NativeClockLCA.interval
  refine ⟨best.1,best.2.1,fun i hl hr => ?_⟩
  have ok : i<size g := by change i<hi+1 at hr; omega
  simpa only [depth,data,array_read g z fits,array_read g i ok] using best.2.2 i hl hr

private theorem leaves_count (g : MarkTree.Tree ℝ) : (leaves g).length=rank.lpack g := by
  induction g with
  | vertex => rfl
  | join l w r il ir => simp [leaves,rank.lpack,il,ir]

private theorem ranked {g : MarkTree.Tree ℝ} (x : Site g) :
    (leaves g)[rank x]'(by rw [leaves_count];exact OrderedCuts.rank_lt x)=x := by
  induction x with
  | vertex => rfl
  | @left l r w x ih =>
    have inside : rank x<((leaves l).map (Site.left (r:=r) (w:=w))).length := by simpa [leaves_count] using OrderedCuts.rank_lt x
    simp only [leaves,rank,List.getElem_append_left inside,List.getElem_map,ih]
  | @right l r w x ih =>
    have after : ((leaves l).map (Site.left (r:=r) (w:=w))).length≤rank.lpack l+rank x := by simp [leaves_count]
    simp only [leaves,rank,List.getElem_append_right after,List.length_map,leaves_count,Nat.add_sub_cancel_left,List.getElem_map,ih]

theorem leaf_exact {g : MarkTree.Tree ℝ} (x : Site g) :
    leaf (build g) (rank x)=name 0 0 (Container.leaf x) := by
  have bound : rank x<(build g).byRank.size := by
    simpa [build,NativeSoftBodyEulerWords.leaves_exact,leaves_count] using OrderedCuts.rank_lt x
  simp only [leaf,Array.getElem?_eq_getElem bound,Option.getD_some]
  simp only [build,NativeSoftBodyEulerWords.leaves_exact,
    List.append_nil,List.getElem_toArray,List.getElem_map,ranked]

theorem leaf_offset {g : MarkTree.Tree ℝ} (x : Site g) : (leaf (build g) (rank x)).ownerSlot=offset x := by
  rw [leaf_exact]
  simp only [name,Nat.zero_add]
  induction x with
  | vertex => rfl
  | left _ ih => simp only [Container.leaf,NativeSoftBodyEulerWords.owner,offset,ih]
  | right _ ih => simp only [Container.leaf,NativeSoftBodyEulerWords.owner,offset,ih]

theorem volume (g : MarkTree.Tree ℝ) :
    (build g).samples.size+3=4*rank.lpack g ∧ (build g).byRank.size=rank.lpack g ∧
      RMQSize.setupCells (build g).samples.size≤160*rank.lpack g := by
  rw [array_size]
  have count := NativeClockLCA.size_leaves g
  refine ⟨count,by simp [build,NativeSoftBodyEulerWords.leaves_exact,leaves_count],?_⟩
  have space := RMQSize.linear (size g)
  omega

end UndirectedSSSP.NativeSoftBodyEulerQueries

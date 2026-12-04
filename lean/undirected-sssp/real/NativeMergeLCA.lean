import NativeClockLCA
import NativeMergeHierarchy

/-! Cache the integer merger key directly in the Euler samples. A query
reads that cached key at the depth minimum; it never walks an ancestor
address to recover a key and never converts a real weight to an integer. -/
namespace UndirectedSSSP.NativeMergeLCA
open NativeMergeHierarchy (Tree Link)
open MarkTree (Site)
open AffordablePlacement (Container)
open NativeClockLCA (Sample visit size offset)
variable {n : Nat} {I : Type*}

def shape : Tree n I Nat → MarkTree.Tree ℝ
  | .leaf _ => .vertex false
  | .join l _ r => .join (shape l) 0 (shape r)

def name : (t : Tree n I Nat) → Site (shape t) → Fin n
  | .leaf x,.vertex _ => x
  | .join l _ _,.left x => name l x
  | .join _ _ r,.right x => name r x

def key : (t : Tree n I Nat) → Container (shape t) → Nat
  | .leaf _,.here => 0
  | .join _ e _,.here => e.height
  | .join l _ _,.left c => key l c
  | .join _ _ r,.right c => key r c

def emit : Tree n I Nat → Int → List (Sample Nat) → List (Sample Nat)
  | .leaf _,d,tail => (0,d)::tail
  | .join l e r,d,tail =>
    (e.height,d)::emit l (d+1) ((e.height,d)::emit r (d+1) ((e.height,d)::tail))

theorem emitted (t : Tree n I Nat) (d : Int) (tail : List (Sample Nat)) :
    emit t d tail=NativeClockLCA.entries (shape t) (key t) d++tail := by
  induction t generalizing d tail with
  | leaf => rfl
  | join l e r il ir => simp [emit,shape,NativeClockLCA.entries,key,il,ir,List.append_assoc]; rfl

def samples (t : Tree n I Nat) := (emit t 0 []).toArray

theorem samples_size (t : Tree n I Nat) : (samples t).size=size (shape t) := by
  simp [samples,emitted,NativeClockLCA.length]

def read (data : Array (Sample Nat)) (i : Nat) : Sample Nat := data[i]?.getD (0,0)
def depth (data : Array (Sample Nat)) (i : Nat) := (read data i).2

theorem read_sample (t : Tree n I Nat) (i : Nat) (fit : i<size (shape t)) :
    read (samples t) i=visit (shape t) (key t) 0 i := by
  have bound : i<(samples t).size := by rwa [samples_size]
  simp only [read,Array.getElem?_eq_getElem bound,Option.getD_some]
  simpa only [samples,emitted,List.append_nil,List.getElem_toArray] using
    NativeClockLCA.entries_get (shape t) (key t) 0 i fit

structure Index where
  data : Array (Sample Nat)
  ranges : EulerRMQ.Index data.size (RMQSize.size data.size)

def prepare (t : Tree n I Nat) : Index :=
  let data := samples t
  ⟨data,EulerRMQ.build (depth data) data.size (RMQSize.size data.size)⟩

def query (idx : Index) (x y : Nat) : Nat :=
  (read idx.data (EulerRMQ.query (depth idx.data) idx.ranges (min x y) (max x y))).1

theorem exact (t : Tree n I Nat) (x y : Site (shape t)) :
    query (prepare t) (offset x) (offset y)=key t (NativeVirtualRosters.lca x y) := by
  let data := samples t
  let lo := min (offset x) (offset y)
  let hi := max (offset x) (offset y)
  have ds : data.size=size (shape t) := samples_size t
  have valid : hi<data.size := by rw [ds]; exact max_lt (NativeClockLCA.offset_lt x) (NativeClockLCA.offset_lt y)
  have steps : SignBlocks.UnitSteps (depth data) data.size := by
    intro i h
    have h' : i+1<size (shape t) := ds ▸ h
    simpa only [depth,data,read_sample t i (by omega),read_sample t (i+1) h'] using
      NativeClockLCA.unit_steps (shape t) (key t) 0 i h'
  let z := EulerRMQ.query (depth data) (EulerRMQ.build (depth data) data.size (RMQSize.size data.size)) lo hi
  have best : RangeMin.Attains (depth data) lo (hi+1) z :=
    (RMQSize.index _ _ _ _ steps ((min_le_left ..).trans (le_max_left ..)) valid).1
  have fit : z<size (shape t) := by have := best.2.1; omega
  change (read data z).1=_
  rw [read_sample t z fit]
  apply NativeClockLCA.interval (shape t) (key t) 0 x y z
  refine ⟨best.1,best.2.1,?_⟩
  intro i low high
  have inside : i<size (shape t) := by change i<hi+1 at high; omega
  simpa only [depth,data,read_sample t z fit,read_sample t i inside] using best.2.2 i low high

theorem leaf_count (t : Tree n I Nat) : OrderedCuts.rank.lpack (shape t)=t.leaves.length := by
  induction t with
  | leaf => rfl
  | join l e r il ir => simp only [shape,OrderedCuts.rank.lpack,Tree.leaves,List.length_append,il,ir]

theorem setup (t : Tree n I Nat) :
    (prepare t).data.size+3=4*t.leaves.length ∧
      RMQSize.setupCells (prepare t).data.size≤160*t.leaves.length := by
  change (samples t).size+3=_ ∧ RMQSize.setupCells (samples t).size≤_
  rw [samples_size]
  have count := NativeClockLCA.size_leaves (shape t)
  rw [leaf_count] at count
  have bound := RMQSize.linear (size (shape t))
  omega

end UndirectedSSSP.NativeMergeLCA

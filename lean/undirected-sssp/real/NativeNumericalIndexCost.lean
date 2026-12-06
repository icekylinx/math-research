import NativeSoftBodyEulerQueries

/-! A measured builder for the shared numerical Euler index. The layout,
Euler word and leaf word are traversed once each. The resulting index is
the exact index consumed by the existing numerical lookup proofs. -/

namespace UndirectedSSSP.NativeNumericalIndexCost
open NativeSoftBodyEulerWords (Layout Word Sample interval tour)
open OrderedCuts (rank)

def nodes : MarkTree.Tree ℝ→Nat
  | .vertex _ => 1
  | .join l _ r => nodes l+nodes r+1

theorem nodes_leaves (g : MarkTree.Tree ℝ) : nodes g+1=2*rank.lpack g := by
  induction g with
  | vertex => rfl
  | join l w r il ir => simp only [nodes,rank.lpack];omega

structure Prepared (g : MarkTree.Tree ℝ) where
  shape : Layout g
  visits : Nat

def prepare : (g : MarkTree.Tree ℝ)→Prepared g
  | .vertex m => ⟨.leaf m,1⟩
  | .join l w r =>
    let left := prepare l
    let right := prepare r
    ⟨.fork left.shape w right.shape (interval left.shape+interval right.shape+3)
      (tour left.shape+tour right.shape+3),left.visits+right.visits+1⟩

@[simp] theorem prepare_exact (g : MarkTree.Tree ℝ) :
    (prepare g).shape=NativeSoftBodyEulerWords.prepare g := by
  induction g with
  | vertex => rfl
  | join l w r il ir => simp only [prepare,NativeSoftBodyEulerWords.prepare,il,ir]

@[simp] theorem prepare_visits (g : MarkTree.Tree ℝ) : (prepare g).visits=nodes g := by
  induction g with
  | vertex => rfl
  | join l w r il ir => simp only [prepare,nodes,il,ir]

def emit : Layout g→Nat→Nat→Int→List Sample→List Sample×Nat
  | .leaf _,base,euler,d,tail => ((⟨base,base+2,euler,0⟩,d)::tail,1)
  | .fork a w b width _,base,euler,d,tail =>
    let here : Sample := (⟨base,base+width,euler+tour a+1,w⟩,d)
    let right := emit b (base+interval a+2) (euler+tour a+2) (d+1) (here::tail)
    let left := emit a (base+1) (euler+1) (d+1) (here::right.1)
    (here::left.1,left.2+right.2+1)

@[simp] theorem emit_exact (shape : Layout g) (base euler : Nat) (d : Int) (tail : List Sample) :
    (emit shape base euler d tail).1=NativeSoftBodyEulerWords.emit shape base euler d tail := by
  induction shape generalizing base euler d tail with
  | leaf => rfl
  | fork a w b width tour il ir => simp only [emit,NativeSoftBodyEulerWords.emit,il,ir]

@[simp] theorem emit_visits (shape : Layout g) (base euler : Nat) (d : Int) (tail : List Sample) :
    (emit shape base euler d tail).2=nodes g := by
  induction shape generalizing base euler d tail with
  | leaf => rfl
  | fork a w b width tour il ir => simp only [emit,nodes,il,ir]

def leaves : Layout g→Nat→Nat→List Word→List Word×Nat
  | .leaf _,base,euler,tail => (⟨base,base+2,euler,0⟩::tail,1)
  | .fork a _ b _ _,base,euler,tail =>
    let right := leaves b (base+interval a+2) (euler+tour a+2) tail
    let left := leaves a (base+1) (euler+1) right.1
    (left.1,left.2+right.2+1)

@[simp] theorem leaves_exact (shape : Layout g) (base euler : Nat) (tail : List Word) :
    (leaves shape base euler tail).1=NativeSoftBodyEulerWords.leaves shape base euler tail := by
  induction shape generalizing base euler tail with
  | leaf => rfl
  | fork a w b width tour il ir => simp only [leaves,NativeSoftBodyEulerWords.leaves,il,ir]

@[simp] theorem leaves_visits (shape : Layout g) (base euler : Nat) (tail : List Word) :
    (leaves shape base euler tail).2=nodes g := by
  induction shape generalizing base euler tail with
  | leaf => rfl
  | fork a w b width tour il ir => simp only [leaves,nodes,il,ir]

structure Built where
  index : NativeSoftBodyEulerQueries.Index
  layoutVisits : Nat
  sampleVisits : Nat
  leafVisits : Nat
  rangeCells : Nat

def assemble (samples : List Sample) (leafRows : List Word) : NativeSoftBodyEulerQueries.Index :=
  let data := samples.toArray
  let depth := fun i => (data[i]?.getD default).2
  ⟨data,leafRows.toArray,EulerRMQ.build depth data.size (RMQSize.size data.size)⟩

def build (g : MarkTree.Tree ℝ) : Built :=
  let shape := prepare g
  let samples := emit shape.shape 0 0 0 []
  let leafRows := leaves shape.shape 0 0 []
  ⟨assemble samples.1 leafRows.1,shape.visits,samples.2,leafRows.2,RMQSize.setupCells samples.1.toArray.size⟩

theorem exact (g : MarkTree.Tree ℝ) : (build g).index=NativeSoftBodyEulerQueries.build g := by
  change assemble (emit (prepare g).shape 0 0 0 []).1 (leaves (prepare g).shape 0 0 []).1=
    assemble (NativeSoftBodyEulerWords.emit (NativeSoftBodyEulerWords.prepare g) 0 0 0 [])
      (NativeSoftBodyEulerWords.leaves (NativeSoftBodyEulerWords.prepare g) 0 0 [])
  rw [emit_exact,leaves_exact,prepare_exact]

theorem scans (g : MarkTree.Tree ℝ) :
    (build g).layoutVisits=nodes g ∧ (build g).sampleVisits=nodes g ∧ (build g).leafVisits=nodes g := by
  simp only [build,prepare_visits,emit_visits,leaves_visits,and_self]

/-- Fixed per-node word work, the two array copies, and all materialized
micro/macro range-table cells. Each record has a fixed number of words. -/
def Built.work (out : Built) : Nat :=
  20*out.layoutVisits+24*out.sampleVisits+12*out.leafVisits+
    out.index.samples.size+out.index.byRank.size+out.rangeCells

theorem range_cells (g : MarkTree.Tree ℝ) :
    (build g).rangeCells=RMQSize.setupCells (build g).index.samples.size := rfl

theorem bound (g : MarkTree.Tree ℝ) : (build g).work≤280*rank.lpack g := by
  obtain ⟨layout,samples,leaves⟩ := scans g
  have count := nodes_leaves g
  have volume := NativeSoftBodyEulerQueries.volume g
  rw [←exact g] at volume
  unfold Built.work
  rw [layout,samples,leaves,range_cells]
  omega

end UndirectedSSSP.NativeNumericalIndexCost

import NativePhysicalRoot
import NativePlanningWords

/-! Inputs to the rooted small-branch shortest-path primitive. The
supplied tree has actual original row IDs, a spanning witness and at
most one fewer row than vertices. Its threshold paths certify a
numerical MST even when real prices tie. All component sizes concern
the actual tree after the designated root is deleted. -/
noncomputable section
namespace UndirectedSSSP.NativeSmallBranchInput
open scoped NNReal
open OriginalSSSP (Edges)
open LocalArms (Uses)
open Bottleneck (Path)
open OriginalOutput (IsDistance)
variable {n m h : Nat}

def Step (es : Edges n m) (ids : List (Fin m)) (ok : ℝ≥0 → Prop) (x y : Fin n) :=
  ∃i∈ids,Uses es x i y ∧ ok (es.get i).weight

structure Input (n m h : Nat) where
  edges : Edges n m
  source : Fin n
  retained : List (Fin m)
  count : retained.length≤n-1
  reaches : ∀x,Path (Step edges retained (fun _ => True)) source x
  minimax : ∀i,Path (Step edges retained (·≤(edges.get i).weight)) (edges.get i).left (edges.get i).right
  branch : ∀ x,x≠source → ∃ vertices : List (Fin n),vertices.length<h ∧ ∀y,
    Path (fun u v => Step edges retained (fun _ => True) u v ∧ u≠source ∧ v≠source) x y → y∈vertices

theorem walks (P : Input n m h) (x : Fin n) : TruncatedPrim.Walk (OriginalLocal.tagged P.edges) P.retained P.source x := by
  apply (P.reaches x).mono
  rintro u v ⟨i,keep,⟨row,read,_,ways⟩,_⟩
  obtain rfl := Option.some.inj read
  rcases ways with ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨(i,false),keep,a,b⟩
  · exact ⟨(i,true),keep,b,a⟩

def rooted (P : Input n m h) :=
  let g := OriginalLocal.tagged P.edges
  NativePhysicalRoot.rooted g (TruncatedPrim.rows g) P.retained P.source (walks P)

structure Result (P : Input n m h) where
  labels : Vector ℝ≥0 n
  exact : ∀v,IsDistance (OriginalSSSP.Graph P.edges) P.source v (labels.get v)

def allowance (n m h : Nat) := m+(n+1)*(1+Accounting.bits (Accounting.bits (h+4)))

/-- The multiplicative constant belongs to the implementation and is
shared by all sizes, branch bounds, and inputs. -/
structure Solver where
  run : {n m h : Nat} → (P : Input n m h) → Result P × Nat
  constant : Nat
  charged : ∀{n m h : Nat} (P : Input n m h),(run P).2≤constant*allowance n m h

end UndirectedSSSP.NativeSmallBranchInput

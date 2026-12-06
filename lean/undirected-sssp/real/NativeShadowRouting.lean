import NativeIntegerRouting
import NativeShadowMergeCost

/-! Number the actual directed planning occurrences and route all their
component requests through one shared LCA index and one bucket sweep.
The observed native names realize the true shadow quotient at each grid
boundary, even when extra structural requests share the same sweep. -/
noncomputable section
namespace UndirectedSSSP.NativeShadowRouting
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowMerge (records)
open NativeGateIndex (table)
open NativeShadowSeeds (input)
open NativeShadowGeometry (Price)
open NativeWideDefining (Vertex)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "V" => 4*(8*N)
local notation "H" => (NativeRadialCompiler.referenceGraph q).reference.index.size
local notation "P" => H+V+V

abbrev Occurrence (limit : Nat) := Fin (input q limit).rows.length

def planning (limit : Nat) : Vector (ShadowCompiler.Row (Vertex q) Price) (input q limit).rows.length :=
  ⟨(input q limit).rows.toArray,List.size_toArray⟩

def make (limit : Nat) (row : ShadowCompiler.Row (Vertex q) Price) (i : Occurrence q limit) :
    NativeIntegerRouting.Request P (Occurrence q limit) :=
  ⟨i,row.tail.natAdd (H+V),row.head.natAdd (H+V)⟩

def requests (limit : Nat) : List (NativeIntegerRouting.Request P (Occurrence q limit)) :=
  let rows := planning q limit
  (List.finRange (input q limit).rows.length).map (fun i => make q limit (rows.get i) i)

theorem request_count (limit : Nat) : (requests q limit).length=(input q limit).rows.length := by
  simp [requests]

theorem numbered (limit : Nat) (i : Occurrence q limit) :
    make q limit ((planning q limit).get i) i∈requests q limit :=
  List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩

def queries (limit : Nat) := NativeIntegerRouting.queries (records q limit) (requests q limit)
def program (limit : Nat) := NativeBucketQueries.program (records q limit) (queries q limit)
def run (limit : Nat) := NativeMergeObserver.run (NativeMergeHierarchy.initial P) (program q limit)

theorem query_count (limit : Nat) : (queries q limit).length≤1024*q.packed.size+80*N := by
  have count := NativeIntegerRouting.query_count (records q limit) (requests q limit)
  rw [request_count] at count
  have rows := NativeShadowSeeds.rows_bound q limit
  change (queries q limit).length≤_ at count
  omega

theorem parent_reads (limit : Nat) :
    (run q limit).reads≤16384*q.packed.size+2848*N+P*(Accounting.L P+3) := by
  have bound := NativeBucketQueries.parent_reads (records q limit) (queries q limit)
  have count := query_count q limit
  have links := NativeShadowMerge.record_count q limit
  change (run q limit).reads≤_ at bound
  omega

def place {Q : Type*} (limit : Nat)
    (qs : List (NativeBucketQueries.Ask P ((table q limit).values.size+1) Q))
    (cut : Nat) (x : Vertex q) : Fin P :=
  NativeBucketReceipts.representative (records q limit) qs cut (x.natAdd (H+V))

theorem classes {Q : Type*} (limit : Nat)
    (qs : List (NativeBucketQueries.Ask P ((table q limit).values.size+1) Q))
    (j : Fin (table q limit).values.size) (x y : Vertex q) :
    place q limit qs (j.val+1) x=place q limit qs (j.val+1) y ↔
      ShadowCompiler.identify (input q limit) ((table q limit).value j.val:Price) x=
        ShadowCompiler.identify (input q limit) ((table q limit).value j.val:Price) y := by
  unfold place
  rw [NativeBucketReceipts.same]
  exact NativeShadowMerge.classes q limit ((table q limit).value j.val) (·<j.val+1)
    (Nat.zero_lt_succ _) (fun a p => a.trans_lt p) (fun r present => by
      simpa only [WithTop.coe_lt_coe] using NativeShadowBuckets.key_cut q limit r present j) x y

theorem root_classes {Q : Type*} (limit : Nat)
    (qs : List (NativeBucketQueries.Ask P ((table q limit).values.size+1) Q)) (x y : Vertex q) :
    place q limit qs ((table q limit).values.size+1) x=place q limit qs ((table q limit).values.size+1) y ↔
      ShadowCompiler.identify (input q limit) ⊤ x=ShadowCompiler.identify (input q limit) ⊤ y := by
  unfold place
  rw [NativeBucketReceipts.same]
  apply NativeShadowMerge.classes q limit ⊤ (·<(table q limit).values.size+1)
    (Nat.zero_lt_succ _) (fun a p => a.trans_lt p)
  intro r present
  have bounded := (NativeShadowBuckets.bucket q limit r present).isLt
  simpa only [WithTop.coe_lt_top,iff_true,NativeShadowBuckets.bucket] using bounded

theorem straddles (limit : Nat) (i : Occurrence q limit)
    (apart : ((planning q limit).get i).tail≠((planning q limit).get i).head)
    (h : Nat) (read : NativeIntegerRouting.locate (records q limit)
      (((planning q limit).get i).tail.natAdd (H+V)) (((planning q limit).get i).head.natAdd (H+V))=some h) :
    ∃ a∈(run q limit).reports,∃ z∈(run q limit).reports,
      a.id=(i,false) ∧ z.id=(i,true) ∧ a.left≠a.right ∧ z.left=z.right := by
  apply NativeIntegerRouting.straddles (records q limit) (requests q limit)
    (make q limit ((planning q limit).get i) i) (numbered q limit i) _ h read
  intro equal
  exact apart (Fin.ext (by have same := congrArg Fin.val equal;dsimp [make] at same;omega))

end UndirectedSSSP.NativeShadowRouting

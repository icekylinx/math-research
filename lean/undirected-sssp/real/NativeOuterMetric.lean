import NativeShadowFinish
import NativeScaleClocks

/-! Price each retained outer connection using its actual edge ID and
the global grid height. Positive buckets have positive physical heights
and every one of their certificate edges costs at most twice that height.
Within a zero encoding, physical atom edges keep their original prices. -/

noncomputable section
set_option maxHeartbeats 1300000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeOuterMetric
open scoped NNReal
open NativeMergeHierarchy (Link Tree)
open NativeScaleRoots (Metric)
open ExecutableFrontend (InputEdges SourceMask)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient) (limit : Nat)
local notation "N" => q.addresses.size
local notation "V" => 4*(8*N)
local notation "H" => (NativeRadialCompiler.referenceGraph q).reference.index.size
local notation "P" => H+V+V
local notation "rows" => NativeShadowMerge.records q limit
local notation "k" => (NativeGateIndex.table q limit).values.size+1
local notation "charge" => NativeRecordLegs.cost q
local notation "price" => NativeShadowFinish.price q limit

theorem bracket (raw : Link P (NativeShadowMerge.Id q) (Fin k)) (inside : raw∈rows) :
    (∃a,raw.id=Sum.inl a ∧ raw.height.val=0) ∨
    (price raw.height.val≤charge raw.id ∧ charge raw.id≤2*price raw.height.val) := by
  rcases List.mem_append.mp inside with atom | physical
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp atom
    exact .inl ⟨a.id,rfl,rfl⟩
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp physical
    right
    let stored := NativeShadowBuckets.bucket q limit r.val r.property
    have accurate := NativeShadowBuckets.bracket q limit r.val r.property
    rw [NativeShadowBuckets.heights_read] at accurate
    exact accurate

theorem positive (h : Nat) (bounded : h<k) (live : 0<h) : 0<price h := by
  have small : h-1<(NativeGateIndex.table q limit).values.size := by omega
  exact (by simpa only [NativeShadowFinish.price,ite_eq_right (Nat.ne_of_gt live)] using
    NativeShadowBuckets.table_positive q limit ⟨h-1,small⟩)

variable (r : Fin ((NativeRadialCompiler.referenceGraph q).reference.index.size+4*(8*q.addresses.size)+4*(8*q.addresses.size))) (t : NativeRecordLegs.Outer q) (read : (NativeIntegerRouting.state (NativeShadowMerge.records q limit)).trees.get r=some t)

include read in
theorem numbered (e : Link P (NativeShadowMerge.Id q) Nat) (seen : e∈t.links) :
    ∃raw∈rows,e.id=raw.id ∧ e.height=raw.height.val := by
  let levels := NativeBucketQueries.levels k
  have held : e∈NativeIntegerMerge.ordered levels rows := NativeMergeHierarchy.forest_link
    (NativeIntegerMerge.sorted _ _ NativeIntegerRouting.ascending) ((NativeMergeHierarchy.mem_forest _ _).mpr ⟨r,read⟩) seen
  obtain ⟨raw,present,rfl⟩ := (NativeIntegerMerge.ordered_mem _ _ _).mp held
  exact ⟨raw,present,rfl,NativeBucketQueries.levels_read raw.height⟩

include read in
theorem physical (e : Link P (NativeShadowMerge.Id q) Nat) (seen : e∈t.links) (live : 0<e.height) :
    0<price e.height ∧ price e.height≤charge e.id ∧ charge e.id≤2*price e.height := by
  obtain ⟨raw,held,id,height⟩ := numbered q limit r t read e seen
  have pos : 0<raw.height.val := height ▸ live
  rw [id,height]
  refine ⟨positive q limit _ raw.height.isLt pos,?_⟩
  rcases bracket q limit raw held with ⟨a,_,zero⟩ | yes
  · omega
  · exact yes

def metric (e : Link P (NativeShadowMerge.Id q) Nat) (seen : e∈t.links) (live : 0<e.height) : Metric :=
  ⟨(price e.height:ℝ),by exact_mod_cast (physical q limit r t read e seen live).1,charge e.id⟩

theorem short (e : Link P (NativeShadowMerge.Id q) Nat) (seen : e∈t.links) (live : 0<e.height) :
    let out := metric q limit r t read e seen live
    (out.length:ℝ)≤2*out.height := by
  exact_mod_cast (physical q limit r t read e seen live).2.2

end UndirectedSSSP.NativeOuterMetric

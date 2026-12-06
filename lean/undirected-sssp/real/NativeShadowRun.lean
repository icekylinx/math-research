import NativeShadowMerge
import NativeVariableRun

/-! Construct the actual outer record stream from one retained atom
pass and one shared gate/corridor index. Each physical row performs only
a zero-price test and a direct copied-location read. -/
noncomputable section
namespace UndirectedSSSP.NativeShadowRun
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGateRangeAssembly (Shared copyLocation)
open NativeShadowBuckets (Row stamp sources)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
set_option maxHeartbeats 2000000
local notation "N" => q.addresses.size
local notation "V" => 4*(8*N)
local notation "H" => (NativeRadialCompiler.referenceGraph q).reference.index.size
local notation "P" => H+V+V
variable (limit : Nat)
abbrev Index := Shared (NativeGateNames.names q) (NativeGateCatalog.edgeSlots q) 1 V

def key (index : Index q) (row : Row q) : Nat :=
  if row.price=0 then 0 else ((copyLocation index 0 (stamp q row)).map (fun loc => loc.index+1)).getD 0

theorem key_exact (index : Index q) (same : index=NativeGateIndex.build q limit) (row : Row q) :
    key q index row=NativeShadowBuckets.key q limit row := by
  subst index
  rfl

def shadow (index : Index q) (same : index=NativeGateIndex.build q limit)
    (row : {r // r∈sources q limit}) :
    NativeMergeHierarchy.Link P (NativeShadowMerge.Id q) (Fin ((NativeGateIndex.table q limit).values.size+1)) :=
  ⟨row.val.tail,row.val.head,.inr row.val,⟨key q index row.val,by
    rw [key_exact q limit index same]
    exact NativeShadowBuckets.key_bound q limit row.val row.property⟩⟩

theorem shadow_exact (index : Index q) (same : index=NativeGateIndex.build q limit)
    (row : {r // r∈sources q limit}) : shadow q limit index same row=NativeShadowMerge.shadow q limit row := by
  have eq := key_exact q limit index same row.val
  unfold shadow NativeShadowMerge.shadow NativeShadowBuckets.bucket
  congr 1
  exact Fin.ext eq

def records :=
  let atoms := NativeVariableRun.retained q (NativeShadowSeeds.seed q limit) (NativeShadowSeeds.back q limit)
  let index := NativeGateIndex.build q limit
  let rows := sources q limit
  atoms.map (NativeShadowMerge.atom q limit) ++ rows.attach.map (shadow q limit index rfl)

theorem exact : records q limit=NativeShadowMerge.records q limit := by
  unfold records NativeShadowMerge.records
  rw [NativeVariableRun.retained_exact]
  rfl

end UndirectedSSSP.NativeShadowRun

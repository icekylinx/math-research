import NativeGateIndex

/-! Atom caps read the already constructed shared gate lookup. No local
atom reconstructs the global price table or runs a fresh binary search. -/
noncomputable section
namespace UndirectedSSSP.NativeAtomCapIndex
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex)
open NativeShadowGeometry (Price)
open NativeGateRangeAssembly (Shared)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
set_option maxHeartbeats 1600000
local notation "N" => q.addresses.size
variable (limit : Nat)

structure Compiled where
  values : Vector Price (4*(8*N))
  values_exact : values=NativeShadowSeeds.computed q limit
  index : Shared (NativeGateNames.names q) (NativeGateCatalog.edgeSlots q) 1 (4*(8*N))
  index_exact : index=NativeGateIndex.build q limit

def build : Compiled q limit :=
  let values := NativeShadowSeeds.computed q limit
  let index := NativeGateIndex.build q limit
  ⟨values,rfl,index,rfl⟩

variable {q limit}

def Compiled.gate (c : Compiled q limit) (x : Vertex q) : Option ℝ≥0 :=
  NativeShadowForest.finite (c.values.get x)

def Compiled.bottom (c : Compiled q limit) (x : Vertex q) : ℝ≥0 :=
  (((c.index.gates.get 0).get x).map (fun loc => c.index.windows.value loc.index)).getD 0

theorem Compiled.gate_exact (c : Compiled q limit) (x : Vertex q) :
    c.gate x=NativeShadowForest.gate q limit x := by
  rw [Compiled.gate,c.values_exact]
  rfl

theorem Compiled.actual (c : Compiled q limit) (x : Vertex q) :
    c.values.get x=ShadowCompiler.price (NativeShadowSeeds.input q limit) x := by
  rw [c.values_exact]
  exact NativeShadowSeeds.computed_at q limit x

theorem Compiled.rounded (c : Compiled q limit) (x : Vertex q) {price : ℝ≥0}
    (finite : c.gate x=some price) (positive : 0<price) :
    price/2<c.bottom x ∧ c.bottom x≤price := by
  rw [c.gate_exact x] at finite
  obtain ⟨loc,read,previous,rounded,_⟩ := NativeGateIndex.finite_gate q limit x price finite positive
  have atIndex : ((c.index.gates.get 0).get x)=some loc := by rw [c.index_exact];exact read
  have windows : c.index.windows=NativeGateIndex.table q limit := by rw [c.index_exact];rfl
  rw [Compiled.bottom,atIndex,Option.map_some,Option.getD_some,windows]
  exact ⟨(div_lt_iff₀ (by norm_num : (0:ℝ≥0)<2)).mpr (by simpa only [mul_comm] using rounded),previous.2.1⟩

theorem Compiled.positive (c : Compiled q limit) (x : Vertex q) {price : ℝ≥0}
    (finite : c.gate x=some price) (positive : 0<price) : 0<c.bottom x :=
  (show (0:ℝ≥0)≤price/2 from zero_le).trans_lt (c.rounded x finite positive).1

theorem Compiled.scaled (c : Compiled q limit) (x : Vertex q) {price rate : ℝ≥0}
    (finite : c.gate x=some price) (positive : 0<price) (rpos : 0<rate) :
    rate*(price/2)<rate*c.bottom x ∧ rate*c.bottom x≤rate*price :=
  ⟨mul_lt_mul_of_pos_left (c.rounded x finite positive).1 rpos,
    mul_le_mul_of_nonneg_left (c.rounded x finite positive).2 zero_le⟩

end UndirectedSSSP.NativeAtomCapIndex

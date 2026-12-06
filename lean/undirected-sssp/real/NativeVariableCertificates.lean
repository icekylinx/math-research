import NativeVariableAtoms

/-! Genuine selected links of every variable-gate atom carry their
original physical walks and their actual planning prices. -/
noncomputable section
namespace UndirectedSSSP.NativeVariableCertificates
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeRadialCompiler (parameters)
open NativeWideRows (edges mesh macroRow)
open NativeWideDefining (Row Vertex role)
open NativeMergeHierarchy (Tree Link)
open NativeShadowGeometry (Price blocks input)
open OriginalOutput (OriginalWalk)
open NativeSelectedPaths (graph)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "P" => parameters N
local notation "G" => geometry q P
local notation "E" => edges q 4
local notation "M" => mesh q 4
local notation "mac" => macroRow q
abbrev Node := NativeWideCutPorts.Node q
abbrev Edge := Link (4*(8*N)) (NativeVariableAtoms.Handle q) ℝ≥0
variable (front back : Vector Price (blocks q))
local notation "state" => NativeVariableAtoms.state q front back
local notation "gate" => ShadowCompiler.price (input q front back)

theorem retained {r : Vertex q} {t : Node q} (read : (state).trees.get r=some t)
    {e : Edge q} (inside : e∈t.links) : e∈NativeVariableAtoms.retained q front back := by
  have sorted := (NativeWideMerge.ordered E M mac).filter (fun e => decide ((e.height:Price)<gate e.tail))
  exact NativeMergeHierarchy.forest_link sorted ((NativeMergeHierarchy.mem_forest _ _).mpr ⟨r,read⟩) inside

theorem original {r : Vertex q} {t : Node q} (read : (state).trees.get r=some t)
    {e : Edge q} (inside : e∈t.links) : ∃i,NativeWideMerge.link E M mac i=e := by
  have stored := (List.mem_filter.mp (retained q front back read inside)).1
  obtain ⟨i,_,hit⟩ := List.mem_map.mp ((NativeWideMerge.sort_perm E M mac).mem_iff.mp stored)
  exact ⟨i,hit⟩

set_option maxHeartbeats 1600000 in
theorem physical {r : Vertex q} {t : Node q} (read : (state).trees.get r=some t)
    (e : Edge q) (inside : e∈t.links) :
    ∃w,OriginalWalk (graph q.numerical) ((NativeRoles.table G).get (role q e.tail).site).host
      ((NativeRoles.table G).get (role q e.head).site).host w ∧ w≤1*e.height := by
  obtain ⟨i,rfl⟩ := original q front back read inside
  let a : Row q := (NativeWideForest.entries E M mac).get i
  have listed : a∈NativeWideForest.inner E M mac := List.get_mem _ i
  have ordinary := ((NativeWideForest.listed E M mac a).mp listed).1
  have stored : a∈NativeWideBlocks.bank E M mac := (List.mem_filter.mp ordinary).1
  obtain ⟨w,route,cost⟩ := NativeWideDefining.paid q a stored
  unfold NativeWideMerge.link
  rw [NativeWideForest.edge]
  refine ⟨w,route,?_⟩
  rw [one_mul]
  exact_mod_cast (le_add_of_nonneg_right (abs_nonneg _)).trans cost

theorem cheap {r : Vertex q} {t : Node q} (read : (state).trees.get r=some t)
    {e : Edge q} (inside : e∈t.links) : (e.height:Price)<gate e.tail :=
  of_decide_eq_true (List.mem_filter.mp (retained q front back read inside)).2

theorem gate_equal {r : Vertex q} {t : Node q} (read : (state).trees.get r=some t)
    {e : Edge q} (inside : e∈t.links) : gate e.tail=gate e.head := by
  have low := cheap q front back read inside
  obtain ⟨i,rfl⟩ := original q front back read inside
  exact (NativeVariableAtoms.restore q front back ⟨_,rfl,rfl,.inl ⟨rfl,rfl⟩⟩ low).2

end UndirectedSSSP.NativeVariableCertificates

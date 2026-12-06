import NativeVariableCenters
import NativeAtomPhases

/-! True role phases of the local center graph. Natural rows pay their
actual clock displacement, and defining stubs keep the physical price
of their retained numbered wide row. -/
noncomputable section
namespace UndirectedSSSP.NativeVariablePhases
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry)
open NativeRadialCompiler (parameters)
open NativeWideRows (edges mesh macroRow)
open NativeWideDefining (Row Vertex role)
open NativeShadowGeometry (Price blocks)
open NativeVariableCertificates (Node Edge)
open NativeLocalCenters (Occurrence Defining Link)
open NativePlanningMetric (sigma)
open NativeRoles (Address)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
set_option maxHeartbeats 2600000
local notation "N" => q.addresses.size
local notation "P" => parameters N
local notation "G" => geometry q P
local notation "E" => edges q 4
local notation "M" => mesh q 4
local notation "mac" => macroRow q

theorem operation {j : Nat} {ports : Fin j→Address N} (ε : ℝ≥0) (e : Occurrence G ports (P).guard) :
    |sigma q (ports e.toPort)-sigma q (ports e.fromPort)|≤
      4*(NativeDemandWords.support G ε (P).guard e.demand:ℝ) := by
  rw [e.fromRole,e.toRole,abs_sub_comm]
  obtain ⟨w,_,paid⟩ := NativePlanningMetric.generated q e.demand e.generated
  have raw := (le_add_of_nonneg_left w.coe_nonneg).trans paid
  have outer : (NativeWideRows.outerPrice q 4 e.demand:ℝ)≤
      4*(NativeDemandWords.support G ε (P).guard e.demand:ℝ) := by
    exact_mod_cast NativePlanningMetric.outer_le q ε e.demand
  exact raw.trans outer

variable (front back : Vector Price (blocks q))

theorem defining {r : Vertex q} {t : Node q}
    (read : (NativeVariableAtoms.state q front back).trees.get r=some t)
    {e : Edge q} (inside : e∈t.links) :
    |sigma q (role q e.head)-sigma q (role q e.tail)|≤(e.height:ℝ) := by
  obtain ⟨i,rfl⟩ := NativeVariableCertificates.original q front back read inside
  let a : Row q := (NativeWideForest.entries E M mac).get i
  have listed : a∈NativeWideForest.inner E M mac := List.get_mem _ i
  have ordinary := ((NativeWideForest.listed E M mac a).mp listed).1
  have stored : a∈NativeWideBlocks.bank E M mac := (List.mem_filter.mp ordinary).1
  obtain ⟨w,_,paid⟩ := NativeWideDefining.paid q a stored
  unfold NativeWideMerge.link
  rw [NativeWideForest.edge,abs_sub_comm]
  exact (le_add_of_nonneg_left w.coe_nonneg).trans paid

variable {front back} (p : NativeVariableCenters.Prepared q front back)
    (r : Vertex q) (t : Node q) (read : p.state.trees.get r=some t)
local notation "piece" => NativeVariableCenters.compile q p r t read
local notation "localPorts" => (role q ∘ (piece).block.names.get)
local notation "localPhase" => (fun i => sigma q (localPorts i))

theorem stubs (f : Defining G localPorts 1) (present : f∈(piece).atom.stubs) :
    |localPhase f.toPort-localPhase f.fromPort|≤4*(f.cost:ℝ) := by
  apply NativeAtomPhases.restricted t (p.valid.joined r t read)
    (NativeAtomBlock.build p.directory p.valid r t read) (NativeAtomBlock.exact p.directory p.valid r t read)
    (·.height) (NativeVariableCertificates.physical q front back (NativeVariableCenters.actual_read q p read))
    (fun x => sigma q (role q x)) 4 _ f present
  intro e inside
  have paid := defining q front back (NativeVariableCenters.actual_read q p read) inside
  have larger : (e.height:ℝ)≤4*(e.height:ℝ) := by nlinarith [e.height.coe_nonneg]
  exact paid.trans larger

theorem plan (ε cap : ℝ≥0) (e : Link G localPorts 1)
    (present : e∈(piece).atom.plan (by norm_num) ε cap) :
    |NativeCenterLegs.offset localPhase e.head-NativeCenterLegs.offset localPhase e.tail|≤4*(e.cost:ℝ) :=
  NativeAtomPhases.plan (by norm_num) ε cap (piece).atom localPhase 4
    (fun f _ => operation q ε f) (stubs q p r t read) e present

theorem legs (ε cap : ℝ≥0) (e : Link G localPorts 1)
    (present : e∈(piece).atom.plan (by norm_num) ε cap) :
    ∃leg : NativeClockGaps.Leg (NativeSelectedPaths.graph q.numerical) (NativeCenterLegs.points G localPorts localPhase)
      (NativeLocalCenters.number e.tail) (NativeLocalCenters.number e.head),leg.cost=5*(e.cost:ℝ) := by
  have actual := NativeCenterLegs.link localPhase 4 e (plan q p r t read ε cap e present)
  simpa only [show (1+4:ℝ≥0)=5 by norm_num,NNReal.coe_mul,NNReal.coe_ofNat] using actual

end UndirectedSSSP.NativeVariablePhases

import NativePhysicalAtomBlocks
import NativeAssignedWeightedSlots

/-! Store ordinary atom gaps at their actual entry and registered block.
Both orientations of a quoted gap debit the same physical entry. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
namespace UndirectedSSSP.NativeAssignedAtomStock
open scoped NNReal BigOperators
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank Entry)
open NativeGraftedClocks (Forest)
open NativeGraftedNames (Directory)
open NativeMemoryGraft (Fees)
open NativeRetimeMixedService (Offer)
open NativePhysicalAtomBlocks (Packet)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {ε : ℝ≥0} {prep : Prepared q (seed q limit) (back q limit)} {cap : NativeAtomCapIndex.Compiled q limit}
  (b : Bank q limit prep cap ε) (eps : 0<ε)
local notation "G" => NativeSelectedPaths.graph q.numerical
local notation "points" => NativePlanningLegs.points q

def blocks : List (Packet q) := (b.rows.toList.filterMap id).flatMap (fun e => NativePhysicalAtomBlocks.generated e eps)
abbrev Index := Fin (blocks b eps).length
def arity (j : Index b eps) := ((blocks b eps).get j).gaps
abbrev Slot := NativeAssignedWeightedSlots.Slot (arity b eps)
def row (s : Slot b eps) : Offer G points := ((blocks b eps).get s.1).row s.2
def price (s : Slot b eps) : ℝ := ((row b eps s).road.amount:ℝ)
def allowance (j : Index b eps) : ℝ :=
  let p := (blocks b eps).get j
  ((455/ε:ℝ≥0):ℝ)*(10*(p.mass:ℝ)+2*(p.unit:ℝ)*(p.gaps+1:Nat))

theorem funded (j : Index b eps) : (∑k : Fin (arity b eps j),price b eps ⟨j,k⟩)≤allowance b eps j := by
  have stored := List.get_mem (blocks b eps) j
  obtain ⟨e,_,issued⟩ := List.mem_flatMap.mp stored
  exact NativePhysicalAtomBlocks.funded e eps _ issued

theorem aggregate (xs : List (Slot b eps × ℝ)) : (xs.map (fun p => p.2*price b eps p.1)).sum≤
    ∑j : Index b eps,NativeAssignedWeightedSlots.peak (arity b eps) xs j*allowance b eps j :=
  NativeAssignedWeightedSlots.bounded (arity b eps) (price b eps) xs (fun s => (row b eps s).road.amount.coe_nonneg) (allowance b eps) (funded b eps)

theorem lookup (e : Entry q limit prep cap ε) (actual : some e∈b.rows.toList) (r : Offer G points)
    (issued : r∈NativePhysicalAtomOffers.ports eps e) : ∃s : Slot b eps,row b eps s=r := by
  obtain ⟨p,listed,k,equal⟩ := NativePhysicalAtomBlocks.locate e eps r issued
  have stored : p∈blocks b eps := List.mem_flatMap.mpr ⟨e,List.mem_filterMap.mpr ⟨some e,actual,rfl⟩,listed⟩
  obtain ⟨j,item⟩ := List.mem_iff_get.mp stored
  subst p
  exact ⟨⟨j,k⟩,equal⟩

variable {f : Forest b} {d : Directory b f} {fees : Fees q ε} (out : NativeMemoryGraft.Output f d fees)
local notation "D" => out.forest eps
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "H" => NativeMemoryJobs.Handle q D
local notation "pts" => NativeCappedMemory.anchors q P D
local notation "table" => NativePhysicalAtomOffers.directory eps b

theorem purchased (x y : H) (r : Offer G pts) (generated : r∈NativePhysicalAtomOffers.pair out eps table x y) :
    ∃s : Slot b eps,(row b eps s).road.amount=r.road.amount ∧ r.src=x ∧ r.dst=y := by
  obtain ⟨e,actual,z,issued,amount,ends⟩ := NativePhysicalAtomOffers.origin out eps x y r generated
  obtain ⟨s,found⟩ := lookup b eps e actual z issued
  exact ⟨s,by rw [found,amount],ends⟩

end UndirectedSSSP.NativeAssignedAtomStock

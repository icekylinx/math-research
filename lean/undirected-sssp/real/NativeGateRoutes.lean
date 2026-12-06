import NativeGateCuts
import ReferenceGateCorridors

/-! Actual planning supports pay a route through the compiled corridor
cuts between their recovered pivots. -/
noncomputable section
namespace UndirectedSSSP.NativeGateRoutes
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (geometry positive)
open NativeRadialCompiler (parameters budgets detours referenceGraph)
open NativeGatePrices (host span)
open NativeRoles (Operation)
open NativeDemandWords (Request)
open NativeWideRows (outerPrice)
open ReferenceGateCorridors (Arc mono)
open ReferenceGateRadii (owner)
open Bottleneck (Path)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} (q : mask.Quotient)
set_option quotPrecheck false
local notation "N" => q.addresses.size
local notation "P" => parameters N
local notation "G" => geometry q P
local notation "data" => NativeRoles.table G
local notation "out" => referenceGraph q

private theorem original (op : Operation (HardeningPipeline.edges q.numerical)) :
    Path (Arc out (span q op)) (owner out (host q op.tail.site)) (owner out (host q op.head.site)) ∧
    Path (Arc out ((detours q).get op.id)) (owner out (host q op.tail.site)) (owner out (host q op.head.site)) := by
  by_cases equal : owner out (host q op.tail.site)=owner out (host q op.head.site)
  · rw [equal]
    exact ⟨.nil _,.nil _⟩
  · have different : host q op.tail.site≠host q op.head.site := fun e => equal (congrArg (owner out) e)
    obtain ⟨i,ends,price,fee⟩ := NativeGatePrices.reference_row q op different
    have shape {c : ℝ≥0} (p : Path (Arc out c) (owner out ((out).reference.edges.get i).left) (owner out ((out).reference.edges.get i).right)) :
        Path (Arc out c) (owner out (host q op.tail.site)) (owner out (host q op.head.site)) := by
      rcases ends with ⟨a,b⟩ | ⟨a,b⟩
      · simpa [a,b] using p
      · simpa [a,b] using Kruskal.reverse_path (fun h => h.reverse) p
    have a := shape (ReferenceGateCorridors.full_row out i)
    rw [price] at a
    have owners : (ReferenceOwnerCoverage.arm out ((out).reference.edges.get i).left).owner ≠
        (ReferenceOwnerCoverage.arm out ((out).reference.edges.get i).right).owner := by
      intro e
      have same := congrArg (ReferenceDetours.pivotHost out) e
      change owner out _=owner out _ at same
      rcases ends with ⟨l,r⟩ | ⟨l,r⟩
      · exact equal (by simpa only [l,r] using same)
      · exact equal (by simpa only [l,r] using same.symm)
    obtain ⟨_,_,_,_,w,path,le⟩ := (ReferenceDetourIndex.price_exact out (positive q) i).2 owners
    have b := ReferenceGateCorridors.full_walk out path
    change Path (Arc out w) (owner out (owner out ((out).reference.edges.get i).left))
      (owner out (owner out ((out).reference.edges.get i).right)) at b
    rw [ReferenceGateCorridors.owner_fixed,ReferenceGateCorridors.owner_fixed] at b
    exact ⟨a,shape (mono (le.trans fee.le) b)⟩

theorem generated (e : Request q.numerical) (built : e.Generated (P).guard data) :
    Path (Arc out (outerPrice q 4 e)) (owner out (host q e.tail.site)) (owner out (host q e.head.site)) := by
  cases e with
  | host wake =>
    have actual := NativeDemandWords.actual_host G (show wake∈NativeRoles.wakes data from built)
    have hard := (NativeRoles.host_sound G wake.guest).1
    have tie : ((data).get wake.host).host=((data).get wake.guest).host := by
      rw [actual]; exact NativeRadialEnvelope.hard_host_self G (positive q) _ hard
    have same : host q wake.host=host q wake.guest :=
      (out).reference.index.unique ((NativeGatePrices.host_site q _).trans (tie.trans (NativeGatePrices.host_site q _).symm))
    change Path _ (owner out (host q wake.host)) (owner out (host q wake.guest))
    rw [same]
    exact .nil _
  | original ord op =>
    obtain ⟨natural,named⟩ := original q op
    let fee := (detours q).get op.id
    let arms := ((budgets q).sites.get op.tail.site).X+((budgets q).sites.get op.head.site).X
    change Path (Arc out (match NativeWideRows.classify q (.original ord op) with
      | .paidMacro => 4*span q op | .stemMacro => 4*fee | .radial => min (4*span q op) (4*arms+fee))) _ _
    cases NativeWideRows.classify q (.original ord op)
    · exact mono (le_mul_of_one_le_left zero_le (by norm_num)) natural
    · exact mono (le_mul_of_one_le_left zero_le (by norm_num)) named
    · by_cases first : 4*span q op≤4*arms+fee
      · rw [min_eq_left first]
        exact mono (le_mul_of_one_le_left zero_le (by norm_num)) natural
      · rw [min_eq_right (le_of_not_ge first)]
        exact mono (le_add_left le_rfl) named

end UndirectedSSSP.NativeGateRoutes

import NativeGraftTreeVolume
import NativeOrdinaryGraftedService

/-! Count the actual clipped ordinary subtree in every installed shell pocket.
The SCC roots inject into the five copies of the active local vertex set.
Summing over the selected disjoint outer pockets counts every wide leaf once. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativeMountedRootVolume
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank Entry)
open NativeGraftedClocks (Zone Root Forest)
open NativeZeroGraft (Shell groups put)
open OrderedCuts (rank)
open NativeCappedForest (ClockTree)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {b : Bank q limit p index ε}

theorem components {a c : Nat} (edges : OriginalSSSP.Edges a c) (flags : Vector Bool c) :
    (NativeBareComponents.partition edges flags).1≤a := by
  let rows := NativeBareComponents.links edges flags
  let out := (NativeRadialSCC.components rows).2
  have injective : Function.Injective out.roots.get := by
    intro x y eq
    exact ((NativeRadialSCC.valid rows).root x).symm.trans ((congrArg out.owner.get eq).trans ((NativeRadialSCC.valid rows).root y))
  change (NativeRadialSCC.components rows).1≤a
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective out.roots.get injective

variable (e : Entry q limit p index ε)
local notation "cache" => e.out.base.cache
local notation "inlet" => NativeAtomServiceGraph.entrance cache
local notation "graph" => NativeAtomServiceGraph.localGraph cache (ε/65)
local notation "conn" => NativeAtomServiceGraph.connected cache (ε/65)
local notation "start" => inlet e.out.piece.atom.anchor
local notation "rank_" => (NativeAtomOrdinaryWord.scale q).rank

theorem ordinary (cp : 0<e.out.value) :
    rank.lpack (NativeOrdinaryGraftedService.ordinary e cp).tree≤10*e.tree.leaves.length := by
  let tree := NativeClippedDiscovery.tree graph e.out.value conn start rank_ 4 (by decide) cp
  let full := NativeClippedDiscovery.complete graph e.out.value conn start rank_ 4 (by decide) cp
  change rank.lpack (tree.erase NativeOrdinaryAddresses.mark)≤_
  rw [NativeOrdinaryAddresses.size tree full]
  have count := components (NativeSubatomZeroNames.graph graph conn start rank_) (NativeSubatomZeroNames.zero graph conn start rank_)
  have order := NativeAtomServiceGraph.order_size cache
  have original : e.out.piece.block.size=e.tree.leaves.length := by
    rw [e.exact]
    exact NativeVariableClocks.size q limit p index e.root e.tree e.stored ε
  exact count.trans ((Nat.add_le_add (Nat.mul_le_mul_left 4 order) order).trans_eq (by rw [original];omega))

private theorem within (z : NativeAtomPockets.Pocket q) (kept : z∈NativeCutComponents.cuts (NativeBufferedForest.run q limit) 1)
    (chosen : NativeAtomPockets.chosen b z=some e) : e.tree.leaves.length≤z.leaves.length := by
    obtain ⟨x,atX,warm,own⟩ := NativeAtomPockets.picked b z chosen
    have injective : Function.Injective (NativeShadowGroups.embed q) := by
      intro x y same
      exact Sum.inr.inj ((NativeShadowMerge.numbering q).injective same)
    have unique := (p.valid.unique e.root e.tree e.stored).map injective
    have within : e.tree.leaves.map (NativeShadowGroups.embed q)⊆z.leaves := by
      intro a held
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp held
      exact (NativeBufferedCuts.closed (NativeVariableCenters.actual_read q p e.stored) z kept own atX warm (.inr v)).mpr ⟨v,hv,rfl⟩
    have count := unique.length_le_of_subset within
    rw [List.length_map] at count
    exact count

theorem pocket (z : Zone b) (kept : z.raw∈NativeCutComponents.cuts (NativeBufferedForest.run q limit) 1) :
    rank.lpack (NativeOrdinaryGraftedService.field z).tree≤10*z.raw.leaves.length := by
  unfold NativeOrdinaryGraftedService.field
  cases cell : z.cell with
  | none =>
    have positive := NativeClockVolume.tree_positive z.raw
    change 1≤10*z.raw.leaves.length
    omega
  | some a =>
    have count := within a z.raw kept (z.stored.symm.trans cell)
    have shallow := (NativeGraftTreeVolume.entry a).trans (Nat.mul_le_mul_left 2 count)
    dsimp only
    split
    · rename_i cp
      split
      · exact (ordinary a cp).trans (Nat.mul_le_mul_left 10 count)
      · exact shallow.trans (by omega)
    · exact shallow.trans (by omega)

theorem root (r : Root b) (actual : r.raw∈NativeBufferedForest.run q limit) :
    rank.lpack (NativeOrdinaryGraftedService.mounted r)≤10*r.raw.leaves.length := by
  have every (z : Zone b) (listed : z∈groups r.shell) : rank.lpack (NativeOrdinaryGraftedService.field z).tree≤10*z.raw.leaves.length := by
    obtain ⟨x,hx⟩ := NativeZeroGraft.reached r.shell z listed
    have kept := r.kept actual x
    rw [hx] at kept
    exact pocket z kept
  have bound := NativeGraftTreeVolume.sum_bound (groups r.shell) (fun z => rank.lpack (NativeOrdinaryGraftedService.field z).tree) (fun z => z.raw.leaves.length) 10 every
  have names := congrArg List.length (NativeForestVolume.cut_names (fun h => decide (h<1)) r.raw)
  rw [←r.pockets,List.flatMap_map,List.length_flatMap] at names
  rw [NativeOrdinaryGraftedService.mounted,NativeGraftTreeVolume.put_size]
  exact bound.trans_eq (congrArg (10*·) names)

theorem forest (f : Forest b) :
    ((List.finRange f.roots.size).map (fun i => rank.lpack (NativeOrdinaryGraftedService.mounted f.roots[i]))).sum≤650*q.addresses.size := by
  have each := NativeGraftTreeVolume.sum_bound (List.finRange f.roots.size) (fun i => rank.lpack (NativeOrdinaryGraftedService.mounted f.roots[i]))
    (fun i => f.roots[i].raw.leaves.length) 10 (fun i _ => root f.roots[i] (f.member i))
  have stored := congrArg (fun xs : List (Root b) => (xs.flatMap (fun r => r.raw.leaves)).length)
    (NativeGraftInventory.array_indices f.roots)
  have raw := congrArg (fun xs => (xs.flatMap NativeMergeHierarchy.Tree.leaves).length) f.sources
  simp only [List.flatMap_map,List.length_flatMap] at stored raw
  have counted := (NativeBufferedForest.partition q limit).length_eq
  rw [List.length_flatMap,List.length_finRange] at counted
  have hosts := (NativeRadialCompiler.referenceGraph q).reference.index.size_le
  rw [stored,raw,counted] at each
  omega

end UndirectedSSSP.NativeMountedRootVolume

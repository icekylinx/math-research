import NativeGraftContainerOrigins

/-! A concrete clipped atom container pulls back to one node of its
own selected physical certificate tree. The materialized subtree mass
at that exact node bounds original host-to-host routes for its ports. -/
noncomputable section
set_option maxHeartbeats 2400000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftAtomContainers
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank Entry)
open NativeWideDefining (Vertex)
open NativeCappedForest (ClockTree capSite)
open NativeAtomMerges (contract project)
open NativeLocalCenters (number)
open AffordablePlacement (Container)
open MarkTree (Site)
open NativeGraftContainerOrigins (erased contracted cap_at cast_site)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {b : Bank q limit p index ε}

theorem traced (e : Entry q limit p index ε) (d : Container e.out.clock.tree) :
    ∃u : NativeAtomReserves.Node e,NativeGraftContainerOrigins.path u=NativeGraftContainerOrigins.address d ∧ ∀i, d.Holds (e.out.clock.addresses.get i) ↔
      number (e.out.base.cache.point i)∈u.tree.leaves := by
  rcases e with ⟨r,t,stored,o,proper⟩
  subst o
  let o := NativeVariableClocks.build q limit p index r t stored ε
  let c := o.base
  let tree := NativeAtomRoot.tree c.cache
  let mark := NativeBaseCuts.mark (n:=o.piece.block.size+o.piece.block.size)
  let raw := tree.erase mark
  have sort : contract raw=c.tree := (congrArg contract (NativeAtomRoot.erased c.cache)).symm.trans (c.cache.tree.trans c.tree_exact.symm)
  obtain ⟨capC,p1,first⟩ := NativeGraftContainerOrigins.traced_contract (NativeCappedForest.cap (o.value:ℝ) c.tree) d
  obtain ⟨mid,p2,second⟩ := NativeGraftContainerOrigins.traced_cap (o.value:ℝ) c.tree capC
  obtain ⟨third,p3,three⟩ := NativeGraftContainerOrigins.traced_cast sort mid
  obtain ⟨prior,p4,four⟩ := NativeGraftContainerOrigins.traced_contract raw third
  obtain ⟨node,p5,five⟩ := NativeGraftContainerOrigins.traced_erase tree mark (NativeAtomRoot.unique c.cache) prior
  refine ⟨node,p5.trans (p4.trans (p3.trans (p2.trans p1))),?_⟩
  intro i
  let a := NativeAtomRoot.site c.cache i
  have actual : o.clock.addresses.get i=project (capSite (o.value:ℝ) (c.addresses.get i)) := Vector.getElem_map _ i.isLt
  have named : tree.name mark a=number (c.cache.point i) := NativeAtomRoot.name c.cache i
  change d.Holds (o.clock.addresses.get i) ↔ number (c.cache.point i)∈node.tree.leaves
  rw [actual,←named]
  exact (first (capSite (o.value:ℝ) (c.addresses.get i))).trans ((second (c.addresses.get i)).trans
    ((three (project a) _ (NativeAtomFibers.projected c i)).trans ((four a).trans (five a))))

theorem support (e : Entry q limit p index ε) (d : Container e.out.clock.tree) :
    ∃u : NativeAtomReserves.Node e,∀i, d.Holds (e.out.clock.addresses.get i) ↔
      number (e.out.base.cache.point i)∈u.tree.leaves := by
  obtain ⟨u,_,law⟩ := traced e d
  exact ⟨u,law⟩

theorem routes (e : Entry q limit p index ε) (eps : 0<ε) (d : Container e.out.clock.tree)
    (cache : NativeAtomReserves.Data e) :
    ∃u : NativeAtomReserves.Node e,(∀i, d.Holds (e.out.clock.addresses.get i) ↔ number (e.out.base.cache.point i)∈u.tree.leaves) ∧
      ∀i j,d.Holds (e.out.clock.addresses.get i) → d.Holds (e.out.clock.addresses.get j) →
        ∃leg : NativeClockGaps.Leg (NativeSelectedPaths.graph q.numerical) (NativeAtomReserves.hosts e) i j,
          leg.cost≤(NativeAtomReserves.reserve cache u:ℝ) := by
  obtain ⟨u,law⟩ := support e d
  exact ⟨u,law,fun i j left right => NativeAtomReserves.path eps cache u i j ((law i).mp left) ((law j).mp right)⟩

end UndirectedSSSP.NativeGraftAtomContainers

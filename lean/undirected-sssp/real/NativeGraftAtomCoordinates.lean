import NativeGraftCopyPockets
import NativeAtomReserves

/-! Identified leaves of an occupied positive atom have identical actual
hard hosts and phases. Active center coordinates are projected back to
hard hosts using the idempotence of the nearest-hard-host assignment. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeGraftAtomCoordinates
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Entry Bank)
open NativeWideDefining (role Vertex)
open NativeGraftedClocks (Root Zone)
open NativeLocalCenters (number)
open NativeAtomReserves (hosts)
open NativePlanningLegs (points)
open NativeShadowGroups (embed)
open NativeZeroGraft (item plain)
open MarkTree (Site)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {b : Bank q limit p index ε}
local notation "G" => NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)
local notation "T" => NativeRoles.table G

theorem positive (i) (x w y) (edge : OriginalOutput.Incident (NativeSelectedPaths.graph q.numerical) i x w y) : 0<w := by
  obtain ⟨e,stored,fee,_⟩ := edge
  have eq := (congrArg OriginalOutput.Edge.weight (Option.some.inj stored)).trans fee
  rw [←eq]
  simpa only [HardeningPipeline.edges_get] using NativeGroupedSolve.positive q i

theorem collapsed (e : Entry q limit p index ε) (eps : 0<ε) (i j : Fin e.out.piece.block.size)
    (equal : e.out.clock.addresses.get i=e.out.clock.addresses.get j) :
    (hosts e).site i=(hosts e).site j ∧ (hosts e).offset i=(hosts e).offset j := by
  rcases e with ⟨r,t,stored,out,e⟩
  subst out
  let o := NativeVariableClocks.build q limit p index r t stored ε
  let c := o.base.cache
  let ports := role q ∘ o.piece.block.names.get
  let phase := fun i => NativePlanningMetric.sigma q (ports i)
  let μ := NativeCenterLegs.points (G) ports phase
  let host := fun v => ((T).get v).host
  have project (k : Fin o.piece.block.size) : host (μ.site (number (c.point k)))=host (ports k).site := by
    cases active : c.active.get k with
    | true =>
      simp only [μ,NativeCenterLegs.points,NativeLocalCenters.decode_number,NativeAtomSnapshot.Raw.point,active,ite_true,
        NativeLocalCenters.center,NativeLocalCenters.site]
    | false =>
      change host (NativeLocalCenters.site (G) ports (NativeLocalCenters.decode (number (c.point k))))=_
      rw [NativeLocalCenters.decode_number]
      simp only [NativeAtomSnapshot.Raw.point,active,Bool.false_eq_true,ite_eq_right not_false,
        NativeLocalCenters.stub,NativeLocalCenters.site]
      exact NativeRadialEnvelope.hard_host_self (G) (NativeGroupedSolve.positive q) _ (NativeRoles.host_sound (G) _).1
  obtain ⟨leg,cost⟩ := NativeVariableFibers.collapsed q limit p index r t stored ε eps i j equal
  have same := congrArg host (NativeLegCoordinates.site positive leg cost)
  have vertical := NativeLegCoordinates.phase leg cost
  exact ⟨(project i).symm.trans (same.trans (project j)),(NativeAtomHosts.phase c phase i).trans
    (vertical.trans (NativeAtomHosts.phase c phase j).symm)⟩

theorem port (e : Entry q limit p index ε) (eps : 0<ε) (v w : Vertex q) (left : v∈e.tree.leaves)
    (right : w∈e.tree.leaves) (equal : e.port v=e.port w) :
    (points q).site (embed q v)=(points q).site (embed q w) ∧
      (points q).offset (embed q v)=(points q).offset (embed q w) := by
  let names := e.out.piece.block
  have a : names.names.get (names.index v)=v := names.lookup v (e.out.piece.names ▸ left)
  have c : names.names.get (names.index w)=w := names.lookup w (e.out.piece.names ▸ right)
  have same := collapsed e eps (names.index v) (names.index w) equal
  have ls := NativePlanningLegs.at_target q v
  have rs := NativePlanningLegs.at_target q w
  rw [ls.1,rs.1,ls.2,rs.2]
  change (((T).get (role q (names.names.get (names.index v))).site).host=
    ((T).get (role q (names.names.get (names.index w))).site).host) ∧
    NativePlanningMetric.sigma q (role q (names.names.get (names.index v)))=
      NativePlanningMetric.sigma q (role q (names.names.get (names.index w))) at same
  rwa [a,c] at same

end UndirectedSSSP.NativeGraftAtomCoordinates

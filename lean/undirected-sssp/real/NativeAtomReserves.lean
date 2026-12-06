import NativeAtomBank
import NativeSubtreeHostMetric

/-! Store the actual capped subtree mass table beside a cached atom.
An administrative group reads its own direct preorder entry. Both the
selected-tree certificate and its hard-host arms are paid by that read. -/
noncomputable section
namespace UndirectedSSSP.NativeAtomReserves
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeAtomBank (Entry)
open NativeLocalCenters (number)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  {q : mask.Quotient} {limit : Nat} {p : NativeVariableCenters.Prepared q (seed q limit) (back q limit)}
  {index : NativeAtomCapIndex.Compiled q limit} {ε : ℝ≥0}
set_option quotPrecheck false
set_option maxHeartbeats 3000000

abbrev tree (e : Entry q limit p index ε) := NativeAtomRoot.tree e.out.base.cache
abbrev Node (e : Entry q limit p index ε) := NativeCertificateRestrictions.Node (tree e)
def fee (e : Entry q limit p index ε) (link : NativeLocalSelected.Edge e.out.piece.block.size) :=
  min link.height (e.out.value:ℝ)

def slot (e : Entry q limit p index ε) (u : Node e) : Fin (NativeSubtreeMasses.run (fee e) (tree e) 0 []).next :=
  ⟨NativeSubtreeMasses.number u,by rw [NativeSubtreeMasses.next];simpa using NativeSubtreeMasses.below u⟩

structure Data (e : Entry q limit p index ε) where
  values : Vector (Option ℝ) (NativeSubtreeMasses.run (fee e) (tree e) 0 []).next
  exact : values=NativeSubtreeMasses.table (fee e) (tree e)

def build (e : Entry q limit p index ε) : Data e := ⟨NativeSubtreeMasses.table (fee e) (tree e),rfl⟩

def amount {e : Entry q limit p index ε} (d : Data e) (u : Node e) : ℝ :=
  (d.values.get (slot e u)).getD 0

theorem read {e : Entry q limit p index ε} (d : Data e) (u : Node e) :
    amount d u=(u.tree.links.map (fee e)).sum := by
  unfold amount
  rw [d.exact]
  have stored := NativeSubtreeMasses.read (fee e) (tree e) u
  change (NativeSubtreeMasses.table (fee e) (tree e)).get (slot e u)=some _ at stored
  rw [stored]
  rfl

theorem nonnegative {e : Entry q limit p index ε} (d : Data e) (u : Node e) : 0≤amount d u := by
  rw [read]
  apply List.sum_nonneg
  intro z found
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp found
  exact NativeLocalShoulders.nonnegative e.out.base.cache (NativeAtomRoot.stored e.out.base.cache)
    (NativeLocalShoulders.links u hf)

def reserve {e : Entry q limit p index ε} (d : Data e) (u : Node e) : ℝ≥0 :=
  ⟨(335/(ε:ℝ))*amount d u,mul_nonneg (div_nonneg (by norm_num) ε.coe_nonneg) (nonnegative d u)⟩

abbrev hosts (e : Entry q limit p index ε) :=
  let g := NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)
  let ports := NativeWideDefining.role q ∘ e.out.piece.block.names.get
  NativeAtomHosts.hosts g ports (fun i => NativePlanningMetric.sigma q (ports i))

theorem path (eps : 0<ε) {e : Entry q limit p index ε} (d : Data e) (u : Node e)
    (i j : Fin e.out.piece.block.size)
    (left : number (e.out.base.cache.point i)∈u.tree.leaves)
    (right : number (e.out.base.cache.point j)∈u.tree.leaves) :
    ∃leg : NativeClockGaps.Leg (NativeSelectedPaths.graph q.numerical) (hosts e) i j,
      leg.cost≤(reserve d u:ℝ) := by
  rcases e with ⟨r,t,stored,out,proper⟩
  subst out
  refine ⟨NativeSubtreeHostMetric.route q limit p index r t stored ε eps u i j left right,?_⟩
  change _≤(335/(ε:ℝ))*amount d u
  rw [read]
  exact NativeSubtreeHostMetric.diameter q limit p index r t stored ε eps u i j left right

theorem writes (e : Entry q limit p index ε) :
    (NativeSubtreeMasses.run (fee e) (tree e) 0 []).rows.length=NativeSubtreeMasses.size (tree e) := by
  simpa using NativeSubtreeMasses.writes (fee e) (tree e) 0 []

end UndirectedSSSP.NativeAtomReserves

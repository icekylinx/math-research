import NativeGraftHostAttachment
import NativeGraftAtomContainers
import NativeCertificateCachedBills

/-! An atom's cached numerical certificate now prices its actual hard
host projections link by link. A shared physical preorder and one LCA
table pay each container's consecutive gaps by twice its own mass. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativeGraftAtomRouter
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Entry)
open NativeWideDefining (role)
open NativeLocalCenters (number)
open NativeClockGaps (Leg)
open AffordablePlacement (Container)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (e : Entry q limit p index ε)
local notation "c" => e.out.base.cache
local notation "P" => NativeRadialCompiler.parameters q.addresses.size
local notation "G" => NativeGroupedSolve.geometry q (P)
local notation "ports" => role q ∘ e.out.piece.block.names.get
local notation "phase" => fun i => NativePlanningMetric.sigma q ((ports) i)

def fee (f : NativeLocalSelected.Edge e.out.piece.block.size) : ℝ≥0 := ((335:ℝ≥0)/ε)*min f.height.toNNReal e.out.value

theorem charged (eps : 0<ε) {r t} (stored : (c).state.trees.get r=some t) {f} (inside : f∈t.links) :
    ∃leg : Leg (NativeSelectedPaths.graph q.numerical) (NativeGraftHostAttachment.anchors (c) (phase)) f.tail f.head,
      leg.cost≤(fee e f:ℝ) := by
  have pos : (0:ℝ)<ε := by exact_mod_cast eps
  have sides {x} (touch : f.tail=x ∨ f.head=x) :
      (NativeGraftHostAttachment.arm (c) x:ℝ)≤(5/(ε:ℝ))*min f.height (e.out.value:ℝ) := by
    have bound := NativeGraftHostAttachment.shoulder (c) stored inside touch
    calc
      _≤5*min f.height (e.out.value:ℝ)/(ε:ℝ) := (le_div_iff₀ pos).mpr (by nlinarith [bound])
      _=_ := by ring
  have left := sides (x:=f.tail) (.inl rfl)
  have right := sides (x:=f.head) (.inr rfl)
  obtain ⟨leg,paid⟩ : ∃leg : Leg (NativeSelectedPaths.graph q.numerical) (NativeCenterLegs.points (G) (ports) (phase)) f.tail f.head,
      leg.cost≤(325/(ε:ℝ))*min f.height (e.out.value:ℝ) := by
    rcases e with ⟨atomId,t0,seen,o,eq⟩
    subst o
    exact NativeVariableMetric.physical q limit p index atomId t0 seen ε eps stored inside
  refine ⟨NativeGraftHostAttachment.transfer (c) (phase) leg,?_⟩
  have nn := NativeLocalShoulders.nonnegative (c) stored inside
  have fh : 0≤f.height := nn.trans (min_le_left _ _)
  rw [NativeGraftHostAttachment.billed,fee,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_min,Real.coe_toNNReal _ fh]
  norm_num
  exact ((add_le_add (add_le_add left paid) right).trans_eq (by ring))

def legs (eps : 0<ε) : NativeCertificateOrder.Edges (c).state (NativeSelectedPaths.graph q.numerical)
    (NativeGraftHostAttachment.anchors (c) (phase)) := fun _ _ stored _ h => Classical.choose (charged e eps stored h)

def query := NativeCertificateMetricCache.query (c).state (NativeAtomRoot.valid (c)) (fee e)

def original (i : Fin e.out.piece.block.size) := number ((c).point i)

def ordered (roster : List (Fin e.out.piece.block.size)) :=
  NativeCertificateCachedBills.shared (c).state (original e) roster

theorem group (eps : 0<ε) (d : Container e.out.clock.tree) (roster : List (Fin e.out.piece.block.size))
    (keep : Fin e.out.piece.block.size→Bool) :
    ∃u : NativeAtomReserves.Node e,
      let chosen := ((ordered e roster).filter (fun i => decide (original e i∈u.tree.leaves))).filter keep
      (∀i,d.Holds (e.out.clock.addresses.get i) ↔ original e i∈u.tree.leaves) ∧
      NativeCertificateCachedBills.bill (c).state (NativeAtomRoot.valid (c)) (fee e) (original e) chosen≤2*(u.tree.links.map (fun f => (fee e f:ℝ))).sum ∧
        ∀i∈chosen,∀j∈chosen,∃path : Leg (NativeSelectedPaths.graph q.numerical) (NativeAtomReserves.hosts e) i j,
          path.cost=(query e (original e i) (original e j):ℝ) := by
  obtain ⟨u,cover⟩ := NativeGraftAtomContainers.support e d
  refine ⟨u,cover,NativeCertificateCachedBills.local_budget (c).state (NativeAtomRoot.valid (c)) (fee e)
    (NativeAtomRoot.id (c)) (NativeAtomRoot.tree (c)) (NativeAtomRoot.stored (c)) (original e) roster keep u,?_⟩
  intro i left j right
  obtain ⟨path,eq⟩ := NativeCertificateCachedBills.realized (c).state (NativeAtomRoot.valid (c)) (fee e)
    (NativeAtomRoot.id (c)) (NativeAtomRoot.tree (c)) (NativeAtomRoot.stored (c)) (legs e eps)
    (fun _ _ stored _ inside => Classical.choose_spec (charged e eps stored inside)) (original e) roster keep u i j left right
  let converted := NativeLegCoordinates.pull (Q:=NativeAtomReserves.hosts e) (id : Fin e.out.piece.block.size→_)
    (fun k => (NativeGraftHostAttachment.port (c) (phase) k).1.symm)
    (fun k => (NativeGraftHostAttachment.port (c) (phase) k).2.symm) path
  exact ⟨converted,eq⟩

end UndirectedSSSP.NativeGraftAtomRouter

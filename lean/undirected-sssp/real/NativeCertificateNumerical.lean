import NativeCertificateMetricCache

/-! The real retained certificate links also form explicit one-edge
legs in their shared numerical forest graph. Their costs are exactly
the stored link fees, including literal zero links. Subtree masses
therefore match the original retained fee sums. -/

noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeCertificateNumerical
open scoped NNReal
open NativeMergeHierarchy (Tree Link State forest)
open NativeCertificateGraph (entries edges Row)
open NativeClockGaps (Anchors Leg Route)
open NativeCertificateTour (Certificate attach)
open NativeCertificateRestrictions (Node)
variable {n : Nat} {I W : Type*}
variable (state : State n I W) (fee : Link n I W→ℝ≥0)
local notation "rs" => entries (forest state)
local notation "input" => edges fee rs
local notation "G" => OriginalSSSP.Graph input

def points (n : Nat) : Anchors (Fin n) (Fin (n+1)) := ⟨Fin.castSucc,fun _ => 0⟩

theorem path (r : Fin n) (t : Tree n I W) (read : state.trees.get r=some t)
    (e : Link n I W) (inside : e∈t.links) : Nonempty (Route G e.tail.castSucc e.head.castSucc (fee e)) := by
  have listed := (NativeMergeHierarchy.mem_forest state t).mpr ⟨r,read⟩
  have stored := (NativeCertificateGraph.contains (forest state) t listed).2 e inside
  obtain ⟨i,hit⟩ := List.mem_iff_get.mp stored
  have row : (input).get i=NativeCertificateGraph.record fee (Row.link e) :=
    (NativeCertificateGraph.get fee rs i).trans (congrArg (NativeCertificateGraph.record fee) hit)
  refine ⟨.edge i (fee e) ?_⟩
  exact ⟨NativeCertificateGraph.record fee (Row.link e),congrArg some row,rfl,Or.inl ⟨rfl,rfl⟩⟩

def leg (r : Fin n) (t : Tree n I W) (read : state.trees.get r=some t)
    (e : Link n I W) (inside : e∈t.links) : Leg G (points n) e.tail e.head :=
  ⟨fee e,Classical.choice (path state fee r t read e inside),0,by simp [points]⟩

theorem cost (r : Fin n) (t : Tree n I W) (read : state.trees.get r=some t)
    (e : Link n I W) (inside : e∈t.links) : (leg state fee r t read e inside).cost=(fee e:ℝ) := by
  simp only [leg,Leg.cost,NNReal.coe_zero,add_zero]

def certificate (r : Fin n) (t : Tree n I W) (read : state.trees.get r=some t) : Certificate G (points n) t :=
  attach t (leg state fee r t read)

theorem priced (r : Fin n) (t : Tree n I W) (read : state.trees.get r=some t) :
    NativeCertificateOrder.Costs (certificate state fee r t read) (fun e => (fee e:ℝ)) :=
  NativeCertificateOrder.attach_costs t (leg state fee r t read) _ (cost state fee r t read)

theorem mass (r : Fin n) (t : Tree n I W) (read : state.trees.get r=some t) :
    (certificate state fee r t read).mass=(t.links.map (fun e => (fee e:ℝ))).sum :=
  NativeCertificateOrder.sum_cost _ _ (priced state fee r t read)

theorem restrict {A J : Type*} {graph : OriginalOutput.Graph A ℝ≥0 J} {pts : Anchors (Fin n) A}
    {t : Tree n I W} (u : Node t) (cert : Certificate graph pts t) (cost : Link n I W→ℝ)
    (priced : NativeCertificateOrder.Costs cert cost) : NativeCertificateOrder.Costs (u.certificate cert) cost := by
  induction u with
  | root => exact priced
  | left u ih => cases cert with
    | fork l edge r => exact ih l priced.1
  | right u ih => cases cert with
    | fork l edge r => exact ih r priced.2.2

theorem subtree (r : Fin n) (t : Tree n I W) (read : state.trees.get r=some t) (u : Node t) :
    (u.certificate (certificate state fee r t read)).mass=(u.tree.links.map (fun e => (fee e:ℝ))).sum :=
  NativeCertificateOrder.sum_cost _ _ (restrict u _ _ (priced state fee r t read))

end UndirectedSSSP.NativeCertificateNumerical

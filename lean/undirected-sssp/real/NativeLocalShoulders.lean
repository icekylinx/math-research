import NativeAtomHosts
import NativeCertificateBounds
import NativeDefiningAtoms

/-! A genuine nontrivial local subtree pays both endpoint host arms
from its own selected links. No whole-atom cap is charged to a small
child. A repeated endpoint uses the stationary original route. -/
noncomputable section
namespace UndirectedSSSP.NativeLocalShoulders
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeCertificateRestrictions (Node)
open NativeAtomSnapshot (Raw)
open NativeAtomPorts (Atom)
open NativeLocalCenters (number)
open NativeRoles (Address)
variable {n m k q : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {ports : Fin q→Address n} {K factor : ℝ≥0}
    {one : 1≤K} {ε cap : ℝ≥0} {a : Atom g ports K factor}

theorem links {N : Nat} {I W : Type*} {t : Tree N I W} (u : Node t) : u.tree.links⊆t.links := by
  induction u with
  | root => exact fun _ h => h
  | left u ih => exact fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ (ih h))
  | right u ih => exact fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ (ih h))

theorem incident {N : Nat} {I W : Type*} (t : Tree N I W) (joined : t.Joined)
    {x y : Fin N} (hx : x∈t.leaves) (hy : y∈t.leaves) (different : x≠y) :
    ∃e∈t.links,e.tail=x ∨ e.head=x := by
  have path := NativeDefiningAtoms.connected t joined hx hy
  cases path with
  | nil => exact (different rfl).elim
  | cons edge _ =>
    obtain ⟨e,seen,way⟩ := edge
    exact ⟨e,seen,way.elim (fun h => .inl h.1) (fun h => .inr h.2)⟩

theorem point_injective (c : Raw one ε cap a) : Function.Injective c.point := by
  intro i j same
  unfold Raw.point at same
  split at same <;> split at same <;> simp_all [NativeLocalCenters.center,NativeLocalCenters.stub]

theorem radius (c : Raw one ε cap a) (i : Fin q) :
    NativeLocalCenters.reserve g ports (c.point i)=NativeAtomHosts.radius c i := by
  cases on : c.active.get i <;>
    simp [Raw.point,NativeAtomHosts.radius,on,NativeLocalCenters.center,NativeLocalCenters.stub,NativeLocalCenters.reserve]

theorem edge (c : Raw one ε cap a) {r : Fin (q+q)} {t : NativeLocalSelected.Tree q}
    (stored : c.state.trees.get r=some t) {e : NativeLocalSelected.Edge q} (seen : e∈t.links)
    (i : Fin q) (touches : e.tail=number (c.point i) ∨ e.head=number (c.point i)) :
    ((ε:ℝ)/5)*(NativeAtomHosts.radius c i:ℝ)≤min e.height (cap:ℝ) := by
  obtain ⟨bound,src,dst,height⟩ := NativeLocalSelected.stored c stored seen
  let row := c.links[e.id]
  have shoulder : NativeAtomHosts.radius c i≤row.cost := by
    rw [←radius c i]
    rcases touches with hit|hit
    · have same : row.tail=c.point i := finSumFinEquiv.injective (src.symm.trans hit)
      exact same ▸ row.leftPaid
    · have same : row.head=c.point i := finSumFinEquiv.injective (dst.symm.trans hit)
      exact same ▸ row.rightPaid
  have paid : ((ε:ℝ)/5)*(NativeAtomHosts.radius c i:ℝ)≤e.height := by
    rw [height]
    exact_mod_cast mul_le_mul_of_nonneg_left shoulder (show (0:ℝ≥0)≤ε/5 from zero_le)
  exact le_min paid (by exact_mod_cast NativeAtomHosts.paid c i)

theorem nonnegative (c : Raw one ε cap a) {r : Fin (q+q)} {t : NativeLocalSelected.Tree q}
    (stored : c.state.trees.get r=some t) {e : NativeLocalSelected.Edge q} (seen : e∈t.links) :
    0≤min e.height (cap:ℝ) := by
  obtain ⟨_,_,_,height⟩ := NativeLocalSelected.stored c stored seen
  rw [height]
  exact le_min (NNReal.coe_nonneg _) cap.coe_nonneg

theorem subtree (c : Raw one ε cap a) (u : Node (NativeAtomRoot.tree c))
    (i j : Fin q) (left : number (c.point i)∈u.tree.leaves) (right : number (c.point j)∈u.tree.leaves)
    (different : i≠j) :
    ((ε:ℝ)/5)*(NativeAtomHosts.radius c i:ℝ)≤(u.tree.links.map (fun e => min e.height (cap:ℝ))).sum := by
  have neq : number (c.point i)≠number (c.point j) :=
    fun eq => different (point_injective c (finSumFinEquiv.injective eq))
  obtain ⟨e,seen,touches⟩ := incident u.tree (u.joined (NativeAtomRoot.joined c)) left right neq
  have one := edge c (NativeAtomRoot.stored c) (links u seen) i touches
  apply one.trans
  refine List.single_le_sum (fun z present => ?_) (min e.height (cap:ℝ)) ?_
  · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp present
    exact nonnegative c (NativeAtomRoot.stored c) (links u hf)
  · exact List.mem_map.mpr ⟨e,seen,rfl⟩

end UndirectedSSSP.NativeLocalShoulders

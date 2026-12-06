import NativeLargePivots
import ReferenceCorridors

/-! On the cached large-instance tree each nearest-ancestor pivot
corridor contributes one actual maximum dart, with distinct lower
pivots and a physical route made of retained original planning IDs. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeCorridors
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected Dart)
open ReferenceCorridors (shape scan Cut requests Certified)
open NativeLargePivots (Stage)
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j)

def price (es : Edges n m) (d : Dart m) := (es.get d.1).weight
def cuts := scan p.marked.get (price es) (shape p.mst.tree none .nil .nil) none []
abbrev requestsOf := requests p.marked.get (shape p.mst.tree none .nil .nil) none []

theorem distinct : ((cuts p).map Cut.lower).Nodup := ReferenceCorridors.scan_distinct p.mst.valid _ _

theorem certified {r} (found : r∈requestsOf p) : Certified (OriginalLocal.tagged es)
    (HandledPrimMST.four (OriginalLocal.tagged es) conn).kept p.marked.get r :=
  ReferenceCorridors.requests_certified (pivot:=p.marked.get) (ReferenceCorridors.ready_shape p.mst.valid
    (.root _) (.nil _) (.nil _)) (arm:=none) trivial (out:=[]) (fun _ h => (List.not_mem_nil h).elim) r found

theorem actual {c} (emitted : c∈cuts p) :
    ∃r∈requestsOf p,c.upper=r.upper ∧ c.lower=r.lower ∧ c.edge∈r.route ∧
      (∀ d∈r.route,price es d≤price es c.edge) ∧ Certified (OriginalLocal.tagged es)
        (HandledPrimMST.four (OriginalLocal.tagged es) conn).kept p.marked.get r := by
  obtain ⟨r,found,a,b,member,most⟩ := ReferenceCorridors.cut_maximal p.marked.get (price es) _ c emitted
  exact ⟨r,found,a,b,member,most,certified p found⟩

theorem complete {r} (issued : r∈requestsOf p) :
    ∃c∈cuts p,c.upper=r.upper ∧ c.lower=r.lower ∧ c.edge∈r.route ∧ (∀d∈r.route,price es d≤price es c.edge) ∧
      ∀ e∈cuts p,e.lower=r.lower → e=c := by
  obtain ⟨c,found,upper,lower,uses,most⟩ := ReferenceCorridors.request_has_cut p.marked.get (price es) _ issued (certified p issued).2.1
  exact ⟨c,found,upper,lower,uses,most,fun e mem atLower => List.inj_on_of_nodup_map (distinct p) mem found (atLower.trans lower.symm)⟩

theorem size : (cuts p).length≤p.selection.pivots.length := by
  have subset : ((cuts p).map Cut.lower).toFinset⊆p.selection.pivots.toFinset := by
    intro v inside
    obtain ⟨c,kept,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp inside)
    obtain ⟨r,_,_,atR,_,_,ends⟩ := actual p kept
    exact List.mem_toFinset.mpr ((NativeLargePivots.marked p c.lower).mp (atR.symm ▸ ends.1))
  have h := Finset.card_le_card subset
  rw [List.toFinset_card_of_nodup (distinct p),List.length_map] at h
  exact h.trans (List.toFinset_card_le _)

end UndirectedSSSP.NativeLargeCorridors

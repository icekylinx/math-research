import NativeAtomCeilings

/-! Every link of the cached local MSF keeps a direct index into its
own physical planning rows. Its actual height is the cached row price
times the common rate, including zero-cost shoulders and turns. -/
noncomputable section
namespace UndirectedSSSP.NativeLocalSelected
open scoped NNReal
open NativeLocalCenters (Occurrence Link number)
open NativeAtomPorts (Atom)
open NativeAtomSnapshot (Raw)
open NativeRoles (Address)
variable {n m k q : Nat} {s : Fin n} {es : OriginalMarks.Original n m}
    {p : OriginalMarks.Prepared es s k} {g : HardeningPipeline.Geometry es p}
    {ports : Fin q→Address n} {K factor : ℝ≥0}
    {one : 1≤K} {ε cap : ℝ≥0} {a : Atom g ports K factor}
abbrev Tree (q : Nat) := NativeMergeHierarchy.Tree (q+q) Nat ℝ
abbrev Edge (q : Nat) := NativeMergeHierarchy.Link (q+q) Nat ℝ

theorem original (c : Raw one ε cap a) {r : Fin (q+q)} {t : Tree q}
    (read : c.state.trees.get r=some t) {e : Edge q} (present : e∈t.links) :
    ∃i : Fin c.links.length,NativeLocalBase.record (NativeLocalCenters.edges (ε/5) c.links) i=e := by
  have built : (NativeAtomMerges.build (ε/5) c.links).trees.get r=some t := by rw [←c.state_exact];exact read
  have origin := NativeMergeHierarchy.forest_link (NativeAtomMerges.sort_order (ε/5) c.links)
    ((NativeMergeHierarchy.mem_forest _ _).mpr ⟨r,built⟩) present
  obtain ⟨i,_,same⟩ := List.mem_map.mp ((NativeLocalBase.perm (NativeLocalCenters.edges (ε/5) c.links)).mem_iff.mp origin)
  exact ⟨i,same⟩

theorem stored (c : Raw one ε cap a) {r : Fin (q+q)} {t : Tree q}
    (read : c.state.trees.get r=some t) {e : Edge q} (present : e∈t.links) :
    ∃h : e.id<c.links.length,e.tail=number c.links[e.id].tail ∧ e.head=number c.links[e.id].head ∧
      e.height=(((ε/5)*c.links[e.id].cost:ℝ≥0):ℝ) := by
  obtain ⟨i,rfl⟩ := original c read present
  refine ⟨i.isLt,?_,?_,?_⟩ <;>
    simp only [NativeLocalBase.record,NativeLocalCenters.edges_get,NativeLocalCenters.Link.edge] <;> rfl

theorem all (c : Raw one ε cap a) : c.links=a.plan one ε cap := by
  rw [c.links_exact,c.short_exact]
  rfl

theorem bounded (c : Raw one ε cap a) {r : Fin (q+q)} {t : Tree q}
    (read : c.state.trees.get r=some t) (D : ℝ≥0) (oneD : 1≤D)
    (stubs : ∀e∈a.stubs,(ε/5)*e.cost≤D*cap) {e : Edge q} (present : e∈t.links) :
    0≤e.height ∧ e.height≤((D*cap:ℝ≥0):ℝ) := by
  obtain ⟨inside,_,_,height⟩ := stored c read present
  have saved : c.links[e.id]∈a.plan one ε cap := (all c) ▸ List.getElem_mem _
  have bounded := NativeAtomCeilings.plan one ε cap D a oneD stubs c.links[e.id] saved
  rw [height]
  exact ⟨NNReal.coe_nonneg _,by exact_mod_cast bounded⟩

end UndirectedSSSP.NativeLocalSelected

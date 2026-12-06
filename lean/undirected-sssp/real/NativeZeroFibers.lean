import NativeAtomMerges
import NativeCertificateTour

/-! Contracting a zero-width join never discards a positive physical
movement. Original endpoint names remain available through an exact
zero-cost route within every contracted leaf. -/
noncomputable section
namespace UndirectedSSSP.NativeZeroFibers
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeCertificateTour (Certificate)
open NativeClockGaps (Leg Anchors)
open NativeCertificateTrace (stationary join)
open NativeAtomMerges (project)
open MarkTree (Site)
variable {n : Nat} {V I J : Type*} {G : OriginalOutput.Graph V ℝ≥0 J} {points : Anchors (Fin n) V}
set_option maxHeartbeats 1800000

def Identified {t : MarkTree.Tree ℝ} (v : NativeAtomMerges.View t) (a b : Site t) : Prop := v.site a=v.site b

def Free : {t : Tree n I ℝ} → Certificate G points t → Prop
  | _,.leaf _ => True
  | _,@Certificate.fork _ _ _ _ _ _ _ _ _ e l bridge r =>
      Free l ∧ (e.height≤0 → bridge.cost=0) ∧ Free r

theorem mass_zero {t : Tree n I ℝ} (cert : Certificate G points t)
    (free : Free cert) (below : ∀e∈t.links,e.height≤0) : cert.mass=0 := by
  induction cert with
  | leaf => rfl
  | @fork l r e L bridge R il ir =>
    rw [Certificate.mass,il free.1 (fun f h => below f (List.mem_cons_of_mem e (List.mem_append_left r.links h))),
      ir free.2.2 (fun f h => below f (List.mem_cons_of_mem e (List.mem_append_right l.links h))),
      free.2.1 (below e List.mem_cons_self)]
    ring

theorem free_attach (t : Tree n I ℝ) (legs : ∀e,e∈t.links→Leg G points e.tail e.head)
    (free : ∀e (present : e∈t.links),e.height≤0 → (legs e present).cost=0) :
    Free (NativeCertificateTour.attach t legs) := by
  induction t with
  | leaf => trivial
  | join l e r il ir =>
    exact ⟨il _ (fun f h => free f (List.mem_cons_of_mem e (List.mem_append_left r.links h))),
      free e List.mem_cons_self,ir _ (fun f h => free f (List.mem_cons_of_mem e (List.mem_append_right l.links h)))⟩

theorem route_zero {t : Tree n I ℝ} (cert : Certificate G points t) (joined : t.Joined)
    (free : Free cert) (below : ∀e∈t.links,e.height≤0) (a b : Fin n) (ha : a∈t.leaves) (hb : b∈t.leaves) :
    (cert.route joined a b ha hb).cost=0 := by
  apply le_antisymm _ (NativeCertificateTrace.nonneg _)
  exact (cert.route_cost joined a b ha hb).trans_eq (mass_zero cert free below)

/-- Distinct original names which acquire one contracted clock address
still carry an actual zero-cost original-graph route. -/
theorem fiber {t : Tree n I ℝ} (cert : Certificate G points t) (joined : t.Joined)
    (ordered : t.Ordered) (free : Free cert) (mark : Fin n→Bool) (a b : Site (t.erase mark))
    (same : project a=project b) :
    ∃leg : Leg G points (t.name mark a) (t.name mark b),leg.cost=0 := by
  induction t with
  | leaf x =>
    cases a;cases b
    exact ⟨stationary x,NativeCertificateTrace.stationary_cost x⟩
  | join l e r il ir =>
    cases cert with
    | fork L bridge R =>
      by_cases pos : 0<e.height
      · change Identified (NativeAtomMerges.view (.join (l.erase mark) e.height (r.erase mark))) a b at same
        rw [NativeAtomMerges.view,dite_eq_left pos] at same
        cases a <;> cases b
        · rename_i a b
          exact il L joined.2.2.1 ordered.1 free.1 a b (Site.left.inj same)
        · cases same
        · cases same
        · rename_i a b
          exact ir R joined.2.2.2 ordered.2.1 free.2.2 a b (Site.right.inj same)
      · have below (f : Link n I ℝ) (h : f∈(Tree.join l e r).links) : f.height≤0 := by
          rcases List.mem_cons.mp h with rfl|old
          · exact le_of_not_gt pos
          · exact (ordered.2.2 f old).trans (le_of_not_gt pos)
        exact ⟨(Certificate.fork L bridge R).route joined _ _ ((Tree.join l e r).name_mem mark a)
          ((Tree.join l e r).name_mem mark b),route_zero _ joined free below _ _ _ _⟩

end UndirectedSSSP.NativeZeroFibers

import NativePricedDiscovery

/-! The pairs actually written with numerical finish times have the
reverse finishing order of the sparse DFS. Each recorded site is the
original head of the discovery arc that reached its child. -/
noncomputable section
namespace UndirectedSSSP.NativeDiscoveryOrder
open scoped NNReal
open NativePricedDiscovery (Arc State scan run empty ids)
open NativeSCCDFS (Rows Trace Edge)
open NativeMergeHierarchy (Acyclic)
variable {A : Type*} {d : Nat} (rows : Vector (List (Arc d A)) d) (dist : A→A→ℝ≥0)

def Names (s : State d A) := s.marks.map Prod.fst=s.search.finished
def Placed (home : Fin d→A→Prop) (s : State d A) := ∀q∈s.marks,home q.1 q.2.1

theorem keeps (home : Fin d→A→Prop) (arcs : ∀i a,a∈rows.get i → home a.target a.head)
    (fuel : Nat) (s : State d A) (x y : A) (todo : List (Arc d A)) (ok : Names s ∧ Placed home s)
    (next : ∀a∈todo,home a.target a.head) :
    Names (scan rows dist fuel s x y todo) ∧ Placed home (scan rows dist fuel s x y todo) := by
  induction fuel generalizing s x y todo with
  | zero => exact ok
  | succ fuel ih =>
    cases todo with
    | nil => exact ok
    | cons a todo =>
      have tail := fun q (m : q∈todo) => next q (List.mem_cons_of_mem a m)
      let moved := NativePricedDiscovery.move dist s x a.tail
      by_cases fresh : s.search.owner.get a.target=none
      · let enter := NativePricedDiscovery.arrive moved a
        let below := scan rows dist fuel enter a.head a.head (rows.get a.target)
        have stored := ih enter a.head a.head (rows.get a.target) ok (arcs a.target)
        change Names below ∧ Placed home below at stored
        have left : Names (NativePricedDiscovery.finish below a) ∧ Placed home (NativePricedDiscovery.finish below a) := by
          refine ⟨congrArg (a.target :: ·) stored.1,?_⟩
          intro q m
          rcases List.mem_cons.mp m with rfl|old
          · exact next _ List.mem_cons_self
          · exact stored.2 _ old
        rw [scan,ite_eq_left fresh]
        exact ih _ a.tail y todo left tail
      · rw [scan,ite_eq_right fresh]
        exact ih _ a.tail y todo ok tail

theorem marked (home : Fin d→A→Prop) (arcs : ∀i a,a∈rows.get i → home a.target a.head)
    (base : A) (seeds : List (Arc d A)) (next : ∀a∈seeds,home a.target a.head) :
    Names (run rows dist base seeds) ∧ Placed home (run rows dist base seeds) :=
  keeps rows dist home arcs _ empty base base seeds ⟨rfl,by simp [Placed,empty]⟩ next

theorem recorded (base : A) (roots : List (Arc d A)) (small : roots.length≤d+1) :
    Trace (ids rows) 0 (NativeSCCDFS.empty d) (roots.map Arc.target) (run rows dist base roots).search
      ((run rows dist base roots).marks.map Prod.fst) := by
  have same := NativePricedDiscovery.agrees rows dist (NativeSCCDFS.budget (ids rows)) empty base base roots
  change (run rows dist base roots).search=NativeSCCDFS.scan (ids rows) 0 (NativeSCCDFS.budget (ids rows)) (NativeSCCDFS.empty d) (roots.map Arc.target) at same
  obtain ⟨post,ok⟩ := NativeSCCDFS.budget_trace (ids rows) 0 (NativeSCCDFS.empty d) (roots.map Arc.target) (by simpa using small)
  rw [←same] at ok
  have written := (marked rows dist (fun _ _ => True) (by simp) base roots (by simp)).1
  have eq : (run rows dist base roots).marks.map Prod.fst=post := written.trans (by simpa [NativeSCCDFS.empty] using ok.finished)
  exact eq.symm ▸ ok

theorem legal (base : A) (roots : List (Arc d A)) (small : roots.length≤d+1)
    (all : ∀i,i∈roots.map Arc.target) (dag : Acyclic (ids rows)) :
    let seq := (run rows dist base roots).marks.map Prod.fst
    seq.Perm (List.finRange d) ∧ seq.Pairwise (fun a b => ¬Edge (ids rows) b a) := by
  let seq := (run rows dist base roots).marks.map Prod.fst
  have t := recorded rows dist base roots small
  refine ⟨(List.perm_ext_iff_of_nodup (NativeFinishSearch.unique t) (List.nodup_finRange d)).mpr ?_,NativeFinishSearch.topological t dag⟩
  intro i
  exact ⟨fun _ => List.mem_finRange _,fun _ => (t.post_mem i).mpr ⟨t.tasks (all i),by simp [NativeSCCDFS.Seen]⟩⟩

end UndirectedSSSP.NativeDiscoveryOrder

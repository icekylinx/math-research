import NativeGraftMicroCoordinates

/-! Pull a concrete clock container through capping and contraction.
Its leaves have exactly the same membership predicate in one original
certificate subtree. This applies even when a zero join has become a
single clock site. -/
noncomputable section
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeGraftContainerOrigins
open AffordablePlacement (Container)
open NativeCappedForest (ClockTree cap capSite)
open NativeAtomMerges (View view contract project)
open NativeCertificateRestrictions (Node)
open NativeMergeHierarchy (Tree)
open MarkTree (Site)

def Pulls {t u : ClockTree} (f : Site t→Site u) := ∀d : Container u,∃c : Container t,∀x,d.Holds (f x) ↔ c.Holds x

theorem join {l r a b : ClockTree} {h w : ℝ} (f : Site l→Site a) (g : Site r→Site b)
    (lift : Site (.join l h r)→Site (.join a w b)) (left : ∀x,lift (.left x)=.left (f x)) (right : ∀x,lift (.right x)=.right (g x))
    (il : Pulls f) (ir : Pulls g) : Pulls lift := by
  intro d
  cases d with
  | here => exact ⟨.here,fun _ => Iff.rfl⟩
  | left d =>
    obtain ⟨c,ok⟩ := il d
    refine ⟨.left c,?_⟩
    intro x
    cases x with
    | left x => rw [left];exact ok x
    | right x => rw [right];rfl
  | right d =>
    obtain ⟨c,ok⟩ := ir d
    refine ⟨.right c,?_⟩
    intro x
    cases x with
    | left x => rw [left];rfl
    | right x => rw [right];exact ok x

theorem cap_at (h : ℝ) (t : ClockTree) : Pulls (capSite h (tree:=t)) := by
  induction t with
  | vertex a => intro d;cases d;exact ⟨.here,fun _ => Iff.rfl⟩
  | join l w r il ir => exact join _ _ _ (fun _ => rfl) (fun _ => rfl) il ir

theorem contracted (t : ClockTree) : Pulls (project (t:=t)) := by
  induction t with
  | vertex a => intro d;cases d;exact ⟨.here,fun _ => Iff.rfl⟩
  | join l w r il ir =>
    change Pulls (view (.join l w r)).site
    by_cases pos : 0<w
    · rw [view,dite_eq_left pos]
      exact join _ _ _ (fun _ => rfl) (fun _ => rfl) il ir
    · rw [view,dite_eq_right pos]
      intro d;cases d;exact ⟨.here,fun _ => Iff.rfl⟩

theorem erased {n : Nat} {I : Type*} (t : Tree n I ℝ) (mark : Fin n→Bool) (unique : t.leaves.Nodup)
    (c : Container (t.erase mark)) : ∃u : Node t,∀x, c.Holds x ↔ t.name mark x∈u.tree.leaves := by
  induction t with
  | leaf a =>
    cases c
    exact ⟨.root,fun x => ⟨fun _ => Tree.name_mem ..,fun _ => trivial⟩⟩
  | join l e r il ir =>
    obtain ⟨left,right,apart⟩ := List.nodup_append.mp unique
    cases c with
    | here => exact ⟨.root,fun x => ⟨fun _ => Tree.name_mem ..,fun _ => trivial⟩⟩
    | left c =>
      obtain ⟨u,ok⟩ := il left c
      refine ⟨.left u,?_⟩
      intro x
      cases x with
      | left x => exact ok x
      | right x =>
        refine ⟨False.elim,fun held => ?_⟩
        exact apart _ (u.subset held) _ (r.name_mem mark x) rfl
    | right c =>
      obtain ⟨u,ok⟩ := ir right c
      refine ⟨.right u,?_⟩
      intro x
      cases x with
      | left x =>
        refine ⟨False.elim,fun held => ?_⟩
        exact apart _ (l.name_mem mark x) _ (u.subset held) rfl
      | right x => exact ok x

theorem cast_site {t u : ClockTree} (eq : t=u) (d : Container u) :
    ∃c : Container t,∀x : Site t,∀y : Site u,HEq x y → (d.Holds y ↔ c.Holds x) := by
  subst u
  exact ⟨d,fun x y h => eq_of_heq h ▸ Iff.rfl⟩

end UndirectedSSSP.NativeGraftContainerOrigins

import NativeScaleClocks
import NativeCertificateOrder

/-! The numerical scale pass skips zero-height clusters. Its retained
positive entries carry their original combined certificate link, including
both endpoint names and its physical fee. The full physical forest remains
available for endpoint queries inside a collapsed zero cluster. -/
noncomputable section
namespace UndirectedSSSP.NativeGraftPositiveScale
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeScaleRoots (Metric)
variable {n : Nat}

abbrev Input (n : Nat) := Tree n ℝ≥0 ℝ
abbrev Edge (n : Nat) := Link n ℝ≥0 ℝ

def view : Input n→Tree n (Edge n) Metric
  | .leaf x => .leaf x
  | .join l e r => if pos : 0<e.height then
      .join (view l) ⟨e.tail,e.head,e,⟨e.height,pos,e.id⟩⟩ (view r)
    else .leaf e.tail

theorem retained (t : Input n) (f : Link n (Edge n) Metric) (held : f∈(view t).links) :
    f.id∈t.links ∧ f.tail=f.id.tail ∧ f.head=f.id.head ∧ f.height.height=f.id.height ∧ f.height.length=f.id.id := by
  induction t with
  | leaf => cases held
  | join l e r il ir =>
    by_cases pos : 0<e.height
    · rw [view,dite_eq_left pos] at held
      rcases List.mem_cons.mp held with rfl|inside
      · exact ⟨List.mem_cons_self,rfl,rfl,rfl,rfl⟩
      · rcases List.mem_append.mp inside with left|right
        · obtain ⟨mem,law⟩ := il left;exact ⟨List.mem_cons_of_mem _ (List.mem_append_left _ mem),law⟩
        · obtain ⟨mem,law⟩ := ir right;exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ mem),law⟩
    · rw [view,dite_eq_right pos] at held;cases held

theorem count (t : Input n) : (view t).links.length≤t.links.length := by
  induction t with
  | leaf => rfl
  | join l e r il ir =>
    by_cases pos : 0<e.height <;> simp [view,pos,Tree.links] <;> omega

private theorem below (t : Input n) {h : ℝ} (bounds : ∀f∈t.links,f.height≤h) : NativeScaleMass.Below (view t) h := by
  cases t with
  | leaf => intro _ absent;contradiction
  | join l e r =>
    cases pos : decide (0<e.height) with
    | true =>
      have live := of_decide_eq_true pos
      intro m chosen
      have eq : (⟨e.height,live,e.id⟩ : Metric)=m := by simpa [view,live,NativeScaleRoots.root] using chosen
      exact eq ▸ bounds _ List.mem_cons_self
    | false =>
      have closed := of_decide_eq_false pos
      intro m no
      simp [view,closed,NativeScaleRoots.root] at no

theorem ordered (t : Input n) (real : t.Ordered) : NativeScaleMass.Ordered (view t) := by
  induction t with
  | leaf => trivial
  | join l e r il ir =>
    by_cases live : 0<e.height
    · rw [view,dite_eq_left live]
      exact ⟨below l (fun f h => real.2.2 f (List.mem_append_left _ h)),below r (fun f h => real.2.2 f (List.mem_append_right _ h)),
        il real.1,ir real.2.1⟩
    · rw [view,dite_eq_right live];trivial

theorem allowance (t : Input n) (real : t.Ordered) (K : ℝ) (Kpos : 0≤K)
    (cost : ∀f∈t.links,(f.id:ℝ)≤K*f.height) (C : Nat) (live : 0<C) :
    NativeScaleClocks.allowance none (NativeScaleMass.native C live (view t))≤
      (3+4*(C:ℝ)*(1+K))*t.links.length := by
  have bounds (f) (held : f∈(view t).links) : (f.height.length:ℝ)≤K*f.height.height := by
    obtain ⟨mem,_,_,height,len⟩ := retained t f held
    rw [height,len];exact cost _ mem
  exact (NativeScaleClocks.reserve C live K Kpos (view t) (ordered t real) bounds).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast count t) (by positivity))

end UndirectedSSSP.NativeGraftPositiveScale

import NativeLargeServiceLedger
import Mathlib.Tactic.Linarith

/-! One postorder of the actual defining tree stores each subatom's
physical span. It pays a route between every pair of its shell-copy
sites and charges each original defining edge exactly once. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeCertificateMass
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeClockGaps (Route)
open OriginalOutput (Graph)
variable {k : Nat} {I W : Type}

def mass (fee : Link k I W→ℝ≥0) : Tree k I W→ℝ≥0
  | .leaf _ => 0
  | .join l e r => mass fee l+fee e+mass fee r

theorem diameter {V E : Type} (G : Graph V ℝ≥0 E) (home : Fin k→V) (fee : Link k I W→ℝ≥0)
    (t : Tree k I W) (joined : t.Joined) (witness : ∀e∈t.links,Nonempty (Route G (home e.tail) (home e.head) (fee e))) :
    ∀x∈t.leaves,∀y∈t.leaves,∃d≤mass fee t,Nonempty (Route G (home x) (home y) d) := by
  induction t with
  | leaf v =>
    intro x hx y hy
    obtain rfl := List.mem_singleton.mp hx
    obtain rfl := List.mem_singleton.mp hy
    exact ⟨0,le_rfl,⟨.point _⟩⟩
  | join l e r il ir =>
    obtain ⟨tail,head,jl,jr⟩ := joined
    have left := il jl (fun a h => witness a (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
    have right := ir jr (fun a h => witness a (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
    obtain ⟨bridge⟩ := witness e List.mem_cons_self
    have across (x : Fin k) (hx : x∈l.leaves) (y : Fin k) (hy : y∈r.leaves) :
        ∃d≤mass fee l+fee e+mass fee r,Nonempty (Route G (home x) (home y) d) := by
      obtain ⟨u,lu,⟨first⟩⟩ := left x hx e.tail tail
      obtain ⟨v,lv,⟨last⟩⟩ := right e.head head y hy
      exact ⟨u+fee e+v,add_le_add (add_le_add_right lu _) lv,⟨(first.join bridge).join last⟩⟩
    intro x hx y hy
    rcases List.mem_append.mp hx with lx|rx <;> rcases List.mem_append.mp hy with ly|ry
    · obtain ⟨d,bound,route⟩ := left x lx y ly
      exact ⟨d,bound.trans ((le_add_of_nonneg_right (zero_le _)).trans (le_add_of_nonneg_right (zero_le _))),route⟩
    · exact across x lx y ry
    · obtain ⟨d,bound,⟨way⟩⟩ := across y ly x rx
      exact ⟨d,bound,⟨way.back⟩⟩
    · obtain ⟨d,bound,route⟩ := right x rx y ry
      exact ⟨d,bound.trans (le_add_of_nonneg_left (zero_le _)),route⟩

theorem volume (fee : Link k I W→ℝ≥0) (t : Tree k I W) (b : ℝ≥0) (cheap : ∀e∈t.links,fee e≤b) :
    mass fee t≤b*(t.links.length:ℝ≥0) := by
  induction t with
  | leaf => simp [mass,Tree.links]
  | join l e r il ir =>
    have L := il (fun a h => cheap a (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
    have R := ir (fun a h => cheap a (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
    change mass fee l+fee e+mass fee r≤_
    calc _ ≤ b*(l.links.length:ℝ≥0)+b+b*(r.links.length:ℝ≥0) := add_le_add (add_le_add L (cheap e List.mem_cons_self)) R
         _ = _ := by simp only [Tree.links,List.length_cons,List.length_append,Nat.cast_add,Nat.cast_one];ring

theorem size (t : Tree k I W) : t.links.length+1=t.leaves.length := by
  induction t with
  | leaf => rfl
  | join l e r il ir =>
    simp only [Tree.links,Tree.leaves,List.length_cons,List.length_append]
    omega

end UndirectedSSSP.NativeLargeCertificateMass

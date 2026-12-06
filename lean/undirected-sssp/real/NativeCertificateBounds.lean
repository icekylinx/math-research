import NativeCertificateRestrictions
import NativeZeroFibers

/-! Physical charge certificates restrict to their actual merge
subtrees. Every group can use its own stored mass; a small child need
not be charged the mass of its entire containing atom. -/
noncomputable section
namespace UndirectedSSSP.NativeCertificateBounds
open scoped NNReal
open NativeMergeHierarchy (Tree Link)
open NativeClockGaps (Leg Anchors)
open NativeCertificateTour (Certificate)
open NativeCertificateRestrictions (Node)
variable {n : Nat} {V I J W : Type*} {G : OriginalOutput.Graph V ℝ≥0 J} {points : Anchors (Fin n) V}

def Bound (fee : Link n I W→ℝ) : {t : Tree n I W} → Certificate G points t → Prop
  | _,.leaf _ => True
  | _,@Certificate.fork _ _ _ _ _ _ _ _ _ e l bridge r => Bound fee l ∧ bridge.cost≤fee e ∧ Bound fee r

theorem attach (t : Tree n I W) (legs : ∀e,e∈t.links→Leg G points e.tail e.head) (fee : Link n I W→ℝ)
    (paid : ∀e (present : e∈t.links),(legs e present).cost≤fee e) : Bound fee (NativeCertificateTour.attach t legs) := by
  induction t with
  | leaf => trivial
  | join l e r il ir =>
    exact ⟨il _ (fun f h => paid f (List.mem_cons_of_mem e (List.mem_append_left r.links h))),
      paid e List.mem_cons_self,ir _ (fun f h => paid f (List.mem_cons_of_mem e (List.mem_append_right l.links h)))⟩

theorem mass {t : Tree n I W} (cert : Certificate G points t) (fee : Link n I W→ℝ) (paid : Bound fee cert) :
    cert.mass≤(t.links.map fee).sum := by
  induction cert with
  | leaf => exact le_rfl
  | @fork l r e L bridge R il ir =>
    change L.mass+bridge.cost+R.mass≤_
    simp only [Tree.links,List.map_cons,List.map_append,List.sum_cons,List.sum_append]
    linarith only [il paid.1,ir paid.2.2,paid.2.1]

theorem restrict {t : Tree n I W} (u : Node t) (cert : Certificate G points t) (fee : Link n I W→ℝ)
    (paid : Bound fee cert) : Bound fee (u.certificate cert) := by
  induction u with
  | root => exact paid
  | left u ih => cases cert with | fork L bridge R => exact ih L paid.1
  | right u ih => cases cert with | fork L bridge R => exact ih R paid.2.2

theorem subtree {t : Tree n I W} (u : Node t) (cert : Certificate G points t) (fee : Link n I W→ℝ)
    (paid : Bound fee cert) : (u.certificate cert).mass≤(u.tree.links.map fee).sum :=
  mass _ _ (restrict u cert fee paid)

theorem route {t : Tree n I W} (u : Node t) (cert : Certificate G points t) (joined : t.Joined)
    (fee : Link n I W→ℝ) (paid : Bound fee cert) (a b : Fin n) (ha : a∈u.tree.leaves) (hb : b∈u.tree.leaves) :
    ((u.certificate cert).route (u.joined joined) a b ha hb).cost≤(u.tree.links.map fee).sum :=
  ((u.certificate cert).route_cost (u.joined joined) a b ha hb).trans (subtree u cert fee paid)

end UndirectedSSSP.NativeCertificateBounds

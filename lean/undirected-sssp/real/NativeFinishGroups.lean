import NativeFinishCertificate

/-! Every strict cut supplies disjoint physical subtrees. The registered
reverse-finish gaps at a parent of mass S have total cost at most
6 S plus twice the allowable discovery price per child. -/

noncomputable section
set_option maxHeartbeats 2300000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeFinishGroups
open scoped NNReal BigOperators
open NativeMergeHierarchy (Tree)
open NativeClockGaps (Anchors)
open NativeCertificateTour (Certificate)
open NativeCertificateRestrictions (Node)
open NativeFinishCertificate (Buckets)
open OriginalOutput (Graph)
variable {n : Nat} {I W V J : Type*} {G : Graph V ℝ≥0 J} {points : Anchors (Fin n) V}

def nodes (accept : W→Bool) : (t : Tree n I W) → List (Node t)
  | .leaf _ => [.root]
  | .join l e r => if accept e.height then [.root] else (nodes accept l).map Node.left++(nodes accept r).map Node.right

theorem node_trees (accept : W→Bool) (t : Tree n I W) : (nodes accept t).map Node.tree=t.cutSubtrees accept := by
  induction t with
  | leaf x => rfl
  | join l e r il ir =>
    cases here : accept e.height with
    | true => simp [nodes,Tree.cutSubtrees,here,Node.tree]
    | false => simpa only [nodes,Tree.cutSubtrees,here,Bool.false_eq_true,ite_false,List.map_append,List.map_map,Function.comp_def,Node.tree] using congrArg₂ (·++·) il ir

theorem mass (accept : W→Bool) (t : Tree n I W) (cert : Certificate G points t) :
    ((nodes accept t).map (fun u => (u.certificate cert).mass)).sum≤cert.mass := by
  induction t with
  | leaf x => cases cert; simp [nodes,Node.certificate,Certificate.mass]
  | join l e r il ir =>
    cases cert with
    | fork L leg R =>
      cases here : accept e.height with
      | true => simp only [nodes,here,ite_true,List.map_singleton,List.sum_singleton,Node.certificate,Certificate.mass]; exact le_rfl
      | false =>
        simp only [nodes,here,Bool.false_eq_true,ite_false,List.map_append,List.map_map,List.sum_append,Certificate.mass]
        change ((nodes accept l).map (fun u => (u.certificate L).mass)).sum+
          ((nodes accept r).map (fun u => (u.certificate R).mass)).sum≤L.mass+leg.cost+R.mass
        linarith [il L,ir R,NativeCertificateTrace.nonneg leg]

theorem positive (accept : W→Bool) (t : Tree n I W) : 0<(nodes accept t).length := by
  induction t with
  | leaf => exact Nat.zero_lt_succ _
  | join l e r il ir =>
    cases here : accept e.height <;> simp [nodes,here];omega

theorem funds (accept : W→Bool) (t : Tree n I W) (cert : Certificate G points t) :
    (∑i : Fin (nodes accept t).length,4*(((nodes accept t).get i).certificate cert).mass)≤4*cert.mass := by
  rw [←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let xs := nodes accept t
  have eq := NativeFinishTimeline.sum_array xs rfl (fun u => (u.certificate cert).mass)
  have same (i : Fin xs.length) : (NativeFinishTimeline.array xs rfl).get i=xs.get i := NativeFinishTimeline.array_get xs rfl i
  rw [show (∑i : Fin (nodes accept t).length,(((nodes accept t).get i).certificate cert).mass)=
      ∑i : Fin xs.length,(((NativeFinishTimeline.array xs rfl).get i).certificate cert).mass from
    Finset.sum_congr rfl (fun i _ => congrArg (fun u : Node t => (u.certificate cert).mass) (same i).symm)]
  exact eq.le.trans (mass accept t cert)

variable {t : Tree n I W} (accept : W→Bool) (cert : Certificate G points t) (joined : t.Joined)
  (clean : t.leaves.Nodup) (z : Fin n) (hz : z∈t.leaves) {Q : ℝ}
variable (buckets : Buckets G points (nodes accept t).get Q) (limit : 0≤Q)

def run := NativeFinishSearch.walk (NativeFinishCertificate.program (nodes accept t).get cert joined clean z hz buckets) (NativeFinishCertificate.rootSweep (nodes accept t).get cert joined z hz) (NativeFinishCertificate.roots (nodes accept t).get cert joined z hz limit) (NativeFinishCertificate.root_sites (nodes accept t).get cert joined z hz limit)

theorem length : (run accept cert joined clean z hz buckets limit).visits.length=(nodes accept t).length := by
  have count := NativeFinishCertificate.root_count (nodes accept t).get cert joined clean z hz limit
  have covered := NativeFinishCertificate.root_cover (nodes accept t).get cert joined z hz limit
  rw [run,NativeFinishSearch.finished,List.length_map]
  exact NativeFinishSearch.length (NativeFinishCertificate.program (nodes accept t).get cert joined clean z hz buckets) (NativeFinishCertificate.roots (nodes accept t).get cert joined z hz limit) (by omega) covered

theorem travel : (run accept cert joined clean z hz buckets limit).cost≤6*cert.mass+2*Q*(nodes accept t).length := by
  have count := NativeFinishCertificate.root_count (nodes accept t).get cert joined clean z hz limit
  have ledger := NativeFinishSearch.total (NativeFinishCertificate.program (nodes accept t).get cert joined clean z hz buckets) (NativeFinishCertificate.rootSweep (nodes accept t).get cert joined z hz) (NativeFinishCertificate.roots (nodes accept t).get cert joined z hz limit) (NativeFinishCertificate.root_sites (nodes accept t).get cert joined z hz limit) (by omega)
    (NativeFinishCertificate.root_cover (nodes accept t).get cert joined z hz limit)
  rw [NativeFinishCertificate.root_cost] at ledger
  have parts := funds accept t cert
  change (run accept cert joined clean z hz buckets limit).cost≤2*cert.mass+
    (∑i : Fin (nodes accept t).length,4*(((nodes accept t).get i).certificate cert).mass)+2*Q*(nodes accept t).length at ledger
  linarith

def rankOrder := NativeFinishSearch.order (NativeFinishCertificate.program (nodes accept t).get cert joined clean z hz buckets) (NativeFinishCertificate.roots (nodes accept t).get cert joined z hz limit)

theorem order (dag : NativeMergeHierarchy.Acyclic (NativeFinishProgram.ids (NativeFinishCertificate.program (nodes accept t).get cert joined clean z hz buckets))) :
    (rankOrder accept cert joined clean z hz buckets limit).Nodup ∧
    (rankOrder accept cert joined clean z hz buckets limit).Pairwise (fun earlier later =>
      ¬NativeSCCDFS.Edge (NativeFinishProgram.ids (NativeFinishCertificate.program (nodes accept t).get cert joined clean z hz buckets)) later earlier) := by
  have count := NativeFinishCertificate.root_count (nodes accept t).get cert joined clean z hz limit
  exact NativeFinishSearch.legal (NativeFinishCertificate.program (nodes accept t).get cert joined clean z hz buckets) (NativeFinishCertificate.roots (nodes accept t).get cert joined z hz limit) (by omega) dag

def childTable (reserve : Vector ℝ (nodes accept t).length) (nonnegative : ∀i,0≤reserve.get i) :=
  let nonempty := positive accept t
  let h : (nodes accept t).length=(nodes accept t).length-1+1 := by omega
  let travel := run accept cert joined clean z hz buckets limit
  let hm := (length accept cert joined clean z hz buckets limit).trans h
  NativeFinishTimeline.children travel hm (Vector.ofFn (fun i => reserve.get (i.cast h.symm))) (by
    intro i
    change 0≤(Vector.ofFn (fun j => reserve.get (j.cast h.symm)))[i.val]
    rw [Vector.getElem_ofFn]
    exact nonnegative _)

theorem registered (reserve : Vector ℝ (nodes accept t).length) (nonnegative : ∀i,0≤reserve.get i) :
    let c := childTable accept cert joined clean z hz buckets limit reserve nonnegative
    c.anchor.toList=(run accept cert joined clean z hz buckets limit).visits.reverse ∧
      (∑e, (c.between e).cost)≤6*cert.mass+2*Q*(nodes accept t).length := by
  exact ⟨NativeFinishTimeline.names ..,(NativeFinishTimeline.budget ..).trans
    (travel accept cert joined clean z hz buckets limit)⟩

end UndirectedSSSP.NativeFinishGroups

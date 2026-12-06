import NativeFinishInstall
import NativeFinishCertificate

/-! One physical child table, integer permutation and prefix-sum prices
come from the same root-constrained discovery. The result retains
the exact rank of every selected child and all original-path gap legs. -/

noncomputable section
set_option maxHeartbeats 1700000
namespace UndirectedSSSP.NativeFinishResult
open scoped NNReal BigOperators
open OriginalOutput (Graph)
open NativeClockGaps (Anchors)
open NativeGapRelease (Children)
open NativeCertificateTour (Certificate)
open NativeCertificateRestrictions (Node)
open NativeFinishCertificate (Buckets home)

structure Result {n : Nat} {V J : Type*} (G : Graph V ℝ≥0 J) (pts : Anchors (Fin n) V)
    (d : Nat) (within : Fin d→Fin n→Prop) (arc : Fin d→Fin d→Prop)
    (mass cutoff : ℝ) (reserve : Fin d→ℝ) where
  rank : Vector Nat d
  order : Vector (Fin d × Fin n) (d-1+1)
  clock : Children G pts (d-1)
  stamps : Vector ℝ (d-1+1)
  ordinal : ∀i,rank.get ((order.get i).1)=i.val
  forward : ∀i j,arc i j → rank.get i<rank.get j
  anchor : ∀i,clock.anchor.get i=(order.get i).2
  belongs : ∀i,within (order.get i).1 (clock.anchor.get i)
  charged : ∀i,clock.reserve.get i=reserve (order.get i).1
  quoted : ∀i,(clock.between i).cost=stamps.get i.castSucc-stamps.get i.succ
  budget : (∑i,(clock.between i).cost)≤6*mass+2*cutoff*d

open NativeFinishProgram (Program Arc)
variable {A V J : Type*} {G : Graph V ℝ≥0 J} {pts : Anchors A V}
  {d : Nat} {within : Fin d→A→Prop} {Q : ℝ}
theorem placed (P : Program G pts within Q) (roots : List (Arc G pts within Q)) (small : roots.length≤d+1)
    (covered : ∀i,i∈roots.map Arc.target) (positive : 0<d) (i : Fin (d-1+1)) :
    (NativeFinishRanks.table P roots).get ((NativeFinishInstall.order P roots small covered positive).get i).1=i.val := by
  let seq := NativeFinishInstall.order P roots small covered positive
  have same : seq.toList.map Prod.fst=NativeFinishSearch.order P roots := by
    simp [seq,NativeFinishInstall.order,NativeFinishInstall.pairs,NativeFinishTimeline.array,NativeFinishSearch.order]
  let j : Fin (NativeFinishSearch.order P roots).length := ⟨i.val,by rw [←same,List.length_map,Vector.length_toList];exact i.isLt⟩
  have atI : (NativeFinishSearch.order P roots).get j=(seq.get i).1 := by
    change (NativeFinishSearch.order P roots)[i.val]'(j.isLt)=(seq.get i).1
    simp only [←same,List.getElem_map,Vector.getElem_toList]
    rfl
  rw [←show (NativeFinishSearch.order P roots).get j=(NativeFinishInstall.order P roots small covered positive |>.get i).1 from atI]
  exact NativeFinishRanks.read P roots small j

variable {n : Nat} {I W : Type*} {graph : Graph V ℝ≥0 J} {points : Anchors (Fin n) V}
  {t : NativeMergeHierarchy.Tree n I W}

def build (groups : Fin d→Node t) (cert : Certificate graph points t) (joined : t.Joined)
    (clean : t.leaves.Nodup) (z : Fin n) (hz : z∈t.leaves) (buckets : Buckets graph points groups Q)
    (qpos : 0≤Q) (positive : 0<d) (reserve : Fin d→ℝ) (valid : ∀i,0≤reserve i)
    (funds : (∑i,4*((groups i).certificate cert).mass)≤4*cert.mass)
    (arc : Fin d→Fin d→Prop)
    (agrees : ∀i j,arc i j → NativeSCCDFS.Edge (NativeFinishProgram.ids
      (NativeFinishCertificate.program groups cert joined clean z hz buckets)) i j)
    (dag : NativeMergeHierarchy.Acyclic (NativeFinishProgram.ids
      (NativeFinishCertificate.program groups cert joined clean z hz buckets))) :
    Result graph points d (home groups) arc cert.mass Q reserve := by
  let prog := NativeFinishCertificate.program groups cert joined clean z hz buckets
  let starts := NativeFinishCertificate.roots groups cert joined z hz qpos
  let base := NativeFinishCertificate.rootSweep groups cert joined z hz
  have align := NativeFinishCertificate.root_sites groups cert joined z hz qpos
  have all := NativeFinishCertificate.root_cover groups cert joined z hz qpos
  have small : starts.length≤d+1 := (NativeFinishCertificate.root_count groups cert joined clean z hz qpos).le.trans (Nat.le_succ _)
  let clock := NativeFinishInstall.children prog starts small all positive base align reserve valid
  let dates := NativeFinishTimeline.clock (NativeFinishSearch.walk prog base starts align)
    (NativeFinishInstall.length prog starts small all positive base align) 0
  refine ⟨NativeFinishRanks.table prog starts,NativeFinishInstall.order prog starts small all positive,
    clock,dates,placed prog starts small all positive,?_,(fun i => NativeFinishInstall.names prog starts small all positive base align reserve valid i),
    (fun i => NativeFinishInstall.belongs prog starts small all positive base align reserve valid i),
    (fun i => NativeFinishInstall.charged prog starts small all positive base align reserve valid i),
    (fun i => NativeFinishInstall.quoted prog starts small all positive base align reserve valid 0 i),?_⟩
  · intro i j edge
    exact NativeFinishRanks.forward prog starts small all dag (agrees i j edge)
  · have total := NativeFinishInstall.budget prog starts small all positive base align reserve valid
    change (∑i,(clock.between i).cost)≤base.cost+(∑i,4*((groups i).certificate cert).mass)+2*Q*d at total
    have rootCost : base.cost=2*cert.mass := NativeFinishCertificate.root_cost ..
    linarith

end UndirectedSSSP.NativeFinishResult

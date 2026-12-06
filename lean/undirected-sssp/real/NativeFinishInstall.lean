import NativeFinishRanks

/-! Couple reverse finishing representatives, per-child reserves and exact
metric quotes in one runtime table. A reserve follows the discovered
child ID even when the first entrance changed its representative. -/

noncomputable section
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeFinishInstall
open scoped NNReal BigOperators
open NativeClockGaps (Anchors)
open NativeFinishProgram (Arc Program)
open NativeCertificateTrace (Trace)
open NativeGapRelease (Children)
open OriginalOutput (Graph)
variable {A V I : Type*} {G : Graph V ℝ≥0 I} {pts : Anchors A V} {d : Nat} {home : Fin d→A→Prop} {Q : ℝ}
variable (P : Program G pts home Q) (roots : List (Arc G pts home Q)) (small : roots.length≤d+1)
  (cover : ∀i,i∈roots.map Arc.target) (nonempty : 0<d)
variable {z : A} (base : Trace G pts z z) (aligned : base.visits=roots.map Arc.tail)

include small cover nonempty in
theorem count : (NativeFinishSearch.outcome P roots).finishes.length=d-1+1 := by
  rw [NativeFinishSearch.length P roots small cover];omega

def pairs := NativeFinishTimeline.array (NativeFinishSearch.outcome P roots).finishes
  (count P roots small cover nonempty)

include small cover nonempty in
theorem length : (NativeFinishSearch.walk P base roots aligned).visits.length=d-1+1 := by
  rw [NativeFinishSearch.finished,List.length_map]
  exact count P roots small cover nonempty

variable (reserve : Fin d→ℝ) (valid : ∀i,0≤reserve i)

def children : Children G pts (d-1) :=
  let chronological := pairs P roots small cover nonempty
  let amounts := chronological.map (fun x => reserve x.1)
  NativeFinishTimeline.children (NativeFinishSearch.walk P base roots aligned) (length P roots small cover nonempty base aligned)
    amounts (fun i => by change 0≤(chronological.map (fun x => reserve x.1))[i.val];rw [Vector.getElem_map];apply valid)

def order := (pairs P roots small cover nonempty).reverse

theorem charged (i : Fin (d-1+1)) :
    (children P roots small cover nonempty base aligned reserve valid).reserve.get i=
      reserve (((order P roots small cover nonempty).get i).1) := by
  change ((pairs P roots small cover nonempty).map (fun x => reserve x.1)).reverse.get i=_
  rw [NativeFinishTimeline.flip_get,order,NativeFinishTimeline.flip_get]
  exact Vector.getElem_map _ i.rev.isLt

theorem names (i : Fin (d-1+1)) :
    (children P roots small cover nonempty base aligned reserve valid).anchor.get i=
      ((order P roots small cover nonempty).get i).2 := by
  change (NativeFinishTimeline.array (NativeFinishSearch.walk P base roots aligned).visits (length P roots small cover nonempty base aligned)).reverse.get i=_
  rw [NativeFinishTimeline.flip_get,order,NativeFinishTimeline.flip_get,pairs,NativeFinishTimeline.array_get,NativeFinishTimeline.array_get]
  simp only [NativeFinishSearch.finished,List.getElem_map]

theorem belongs (i : Fin (d-1+1)) :
    home ((order P roots small cover nonempty).get i).1
      ((children P roots small cover nonempty base aligned reserve valid).anchor.get i) := by
  rw [names]
  apply NativeFinishRanks.represented P roots
  unfold order pairs
  rw [NativeFinishTimeline.flip_get,NativeFinishTimeline.array_get]
  apply List.mem_reverse.mpr
  exact List.getElem_mem _

theorem quoted (time : ℝ) (i : Fin (d-1)) :
    let stamps := NativeFinishTimeline.clock (NativeFinishSearch.walk P base roots aligned)
      (length P roots small cover nonempty base aligned) time
    ((children P roots small cover nonempty base aligned reserve valid).between i).cost=stamps.get i.castSucc-stamps.get i.succ :=
  NativeFinishTimeline.quoted ..

theorem budget : (∑i,((children P roots small cover nonempty base aligned reserve valid).between i).cost)≤
    base.cost+(∑i : Fin d,P.allowance i)+2*Q*d :=
  (NativeFinishTimeline.budget ..).trans (NativeFinishSearch.total P base roots aligned small cover)

end UndirectedSSSP.NativeFinishInstall

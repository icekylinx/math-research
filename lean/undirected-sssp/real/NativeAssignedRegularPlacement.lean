import NativeAssignedRegularRows

/-! Interpret the retained numerical ancestor words as physical moves.
This file is the erased geometric correctness layer of the scan; its
chosen containers are not an extra runtime ancestor search. The native
builder consumes the recorded integer owner and first/rear coordinates. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedRegularPlacement
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Side Frame)
open NativeSoftBodyEulerWords (Word name)
open NativePhysicalExtremes (Position fixed extreme site)
open NativeAssignedRegularGeometry (Motion Covers)
open NativeAssignedRegularScan (State Valid Request)
open AffordablePlacement (Container front)
open OrderedCuts (Location Hierarchy permits)
open MarkTree (Site)
variable {d : Nat} {trees : Nat→ClockTree}
  (whereAt : Fin d→Location trees) (allowance : Fin d→ℝ) (direction : Fin d→Side)
  (s : State d) (valid : Valid whereAt allowance s.words) (positive : ∀i,0≤allowance i)

def chosen (i : Fin d) : Container (trees (whereAt i).tree) :=
  match stored : s.words.get i with
  | none => Container.leaf (whereAt i).site
  | some w => Classical.choose (valid i w stored)

private theorem leaf_height {t : ClockTree} (x : Site t) : (Container.leaf x).height=0 := by
  induction x with
  | vertex => rfl
  | left _ ih | right _ ih => exact ih

include positive in
theorem chosen_spec (i : Fin d) : (chosen whereAt allowance s valid i).Holds (whereAt i).site ∧
    (chosen whereAt allowance s valid i).height≤allowance i := by
  unfold chosen
  split
  · exact ⟨Container.leaf_holds _,(leaf_height _).le.trans (positive i)⟩
  · exact (Classical.choose_spec (valid i _ ‹_›)).2

theorem chosen_word (i : Fin d) (w : Word) (stored : s.words.get i=some w) :
    name 0 0 (chosen whereAt allowance s valid i)=w := by
  unfold chosen
  split
  · rename_i absent
    rw [absent] at stored
    contradiction
  · rename_i old same
    have equal : old=w := Option.some.inj (same.symm.trans stored)
    subst old
    exact (Classical.choose_spec (valid i w same)).1.symm

def motion (i : Fin d) : Motion (whereAt i).site (direction i) (allowance i) :=
  let c := chosen whereAt allowance s valid i
  let info := chosen_spec whereAt allowance s valid positive i
  if dir : direction i=.front then
    ⟨extreme true c (whereAt i).site info.1,.inr (by rw [dir];exact ⟨c,info.1,rfl⟩),by rw [(NativePhysicalExtremes.extreme_coords ..).1];exact info.2⟩
  else if dir : direction i=.rear then
    ⟨extreme false c (whereAt i).site info.1,.inr (by rw [dir];exact ⟨c,info.1,rfl⟩),by rw [(NativePhysicalExtremes.extreme_coords ..).1];exact info.2⟩
  else
    ⟨fixed (whereAt i).site,.inl rfl,by rw [(NativePhysicalExtremes.fixed_coords _).1,leaf_height];exact positive i⟩

def transport (loc : Location trees) (c : Container (trees loc.tree))
    (root : Nat) (x : Site (trees root)) (at_ : loc=⟨root,x⟩) : Container (trees root) :=
  cast (congrArg (fun loc : Location trees => Container (trees loc.tree)) at_) c

private theorem transport_spec (loc : Location trees) (c : Container (trees loc.tree))
    (root : Nat) (x : Site (trees root)) (at_ : loc=⟨root,x⟩) (a : ℝ)
    (known : c.Holds loc.site ∧ c.height≤a) :
    (transport loc c root x at_).Holds x ∧ (transport loc c root x at_).height≤a := by
  cases at_
  exact known

private theorem transport_name (loc : Location trees) (c : Container (trees loc.tree))
    (root : Nat) (x : Site (trees root)) (at_ : loc=⟨root,x⟩) :
    name 0 0 (transport loc c root x at_)=name 0 0 c := by
  cases at_
  rfl

def localChosen (i : Fin d) (root : Nat) (x : Site (trees root)) (at_ : whereAt i=⟨root,x⟩) : Container (trees root) :=
  transport (whereAt i) (chosen whereAt allowance s valid i) root x at_

include positive in
theorem local_spec (i : Fin d) (root : Nat) (x : Site (trees root)) (at_ : whereAt i=⟨root,x⟩) :
    (localChosen whereAt allowance s valid i root x at_).Holds x ∧
      (localChosen whereAt allowance s valid i root x at_).height≤allowance i :=
  transport_spec (whereAt i) (chosen whereAt allowance s valid i) root x at_ (allowance i)
    (chosen_spec whereAt allowance s valid positive i)

theorem local_word (i : Fin d) (root : Nat) (x : Site (trees root)) (at_ : whereAt i=⟨root,x⟩)
    (w : Word) (stored : s.words.get i=some w) :
    name 0 0 (localChosen whereAt allowance s valid i root x at_)=w :=
  (transport_name (whereAt i) (chosen whereAt allowance s valid i) root x at_).trans
    (chosen_word whereAt allowance s valid i w stored)

def localMotion (i : Fin d) (root : Nat) (x : Site (trees root)) (at_ : whereAt i=⟨root,x⟩) :
    Motion x (direction i) (allowance i) :=
  let c := localChosen whereAt allowance s valid i root x at_
  let info := local_spec whereAt allowance s valid positive i root x at_
  if dir : direction i=.front then
    ⟨extreme true c x info.1,.inr (by rw [dir];exact ⟨c,info.1,rfl⟩),by rw [(NativePhysicalExtremes.extreme_coords ..).1];exact info.2⟩
  else if dir : direction i=.rear then
    ⟨extreme false c x info.1,.inr (by rw [dir];exact ⟨c,info.1,rfl⟩),by rw [(NativePhysicalExtremes.extreme_coords ..).1];exact info.2⟩
  else
    ⟨fixed x,.inl rfl,by rw [(NativePhysicalExtremes.fixed_coords _).1,leaf_height];exact positive i⟩

include positive in
/-- The numerical retained-entry inequality is sufficient to cover both
ends of any actually assigned LCA. -/
theorem covers_lca (i : Fin d) (root : Nat) (x y : Site (trees root)) (at_ : whereAt i=⟨root,x⟩)
    (w : Word) (stored : s.words.get i=some w) (earlier : w.enter≤front (NativeVirtualRosters.lca x y)) :
    (localChosen whereAt allowance s valid i root x at_).Holds y := by
  let c := localChosen whereAt allowance s valid i root x at_
  have own := (local_spec whereAt allowance s valid positive i root x at_).1
  have word := local_word whereAt allowance s valid i root x at_ w stored
  have entry := congrArg Word.enter word
  have entry : front c=w.enter := by simpa only [name,Nat.zero_add,c] using entry
  have inside := NativeAssignedRegularScan.ancestors x (NativeVirtualRosters.lca x y) c
    (NativeAssignedRegularRequests.ends x y).1 own (entry.trans_le earlier)
  exact NativeAssignedRegularScan.contains inside (NativeAssignedRegularRequests.ends x y).2

section Finished
omit s valid
variable (requests : List (Request whereAt allowance))
local notation "result" => NativeAssignedRegularScan.run whereAt allowance requests
local notation "checked" => NativeAssignedRegularScan.valid whereAt allowance requests

include positive in
/-- Every original row is paid after the actual assigned-ancestor scan,
even when later requests raise either endpoint to a larger ancestor. -/
theorem paid (r : NativeAssignedRegularRequests.Row whereAt allowance direction)
    (present : ∀picked,NativeAssignedRegularRequests.issue whereAt allowance direction r=some picked→picked∈requests)
    (f : Frame (trees r.root)) (shape : Hierarchy (trees r.root)) :
    permits r.work
      (site f (localMotion whereAt allowance direction result checked positive r.tail r.root r.first r.tail_at).position)
      (site f (localMotion whereAt allowance direction result checked positive r.head r.root r.last r.head_at).position) := by
  apply NativeAssignedRegularGeometry.adjusted f shape _ _ r.tail_safe r.head_safe
  cases issued : NativeAssignedRegularRequests.issue whereAt allowance direction r with
  | none => exact .inl (NativeAssignedRegularRequests.unnecessary whereAt allowance direction r issued)
  | some picked =>
    obtain ⟨word,which⟩ := NativeAssignedRegularRequests.selected whereAt allowance direction r picked issued
    obtain ⟨w,stored,earlier⟩ := NativeAssignedRegularScan.issued_word whereAt allowance requests picked (present picked issued)
    have before : w.enter≤front (NativeVirtualRosters.lca r.first r.last) := by
      simpa only [word,r.joint_eq,name,Nat.zero_add] using earlier
    rcases which with ⟨atTail,dir,_⟩|⟨atHead,dir,_⟩
    · rw [atTail] at stored
      let c := localChosen whereAt allowance result checked r.tail r.root r.first r.tail_at
      have info := local_spec whereAt allowance result checked positive r.tail r.root r.first r.tail_at
      have covers := covers_lca whereAt allowance result checked positive r.tail r.root r.first r.last r.tail_at w stored before
      exact .inr (.inl ⟨c,info.1,by simp only [localMotion,dir,c,reduceCtorEq,dite_true,dite_false],covers⟩)
    · rw [atHead] at stored
      let c := localChosen whereAt allowance result checked r.head r.root r.last r.head_at
      have info := local_spec whereAt allowance result checked positive r.head r.root r.last r.head_at
      have reverse : w.enter≤front (NativeVirtualRosters.lca r.last r.first) := by rwa [NativeVirtualRosters.lca_comm]
      have covers := covers_lca whereAt allowance result checked positive r.head r.root r.last r.first r.head_at w stored reverse
      exact .inr (.inr ⟨c,info.1,by simp only [localMotion,dir,c,reduceCtorEq,dite_true,dite_false],covers⟩)

end Finished

end UndirectedSSSP.NativeAssignedRegularPlacement

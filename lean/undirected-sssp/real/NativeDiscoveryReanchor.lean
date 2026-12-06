import NativeDiscoveryPackets
import NativeNumericalNeighbors
import NativeCertificateTrace

/-! Keep true DFS transition routes when transferring a packet to the
calendar's registered first-child anchors. A skipped interval uses
the difference of its two finite timestamps; its route proof composes
the original adjacent transitions. Each retained endpoint connector
is paid at most twice, including when interior children are silent. -/
noncomputable section
namespace UndirectedSSSP.NativeDiscoveryReanchor
open scoped NNReal BigOperators
open NativeClockGaps (Leg Anchors)
open NativeGapRelease (Children)
open NativeCertificateTrace (stationary join)
variable {k d : Nat} {A V J : Type*} {G : OriginalOutput.Graph V ℝ≥0 J} {pts : Anchors A V}
variable (c : Children G pts k) (stamp : Fin (k+1)→ℝ)
    (timed : ∀i : Fin k,(c.between i).cost=stamp i.castSucc-stamp i.succ)

include timed in
theorem interval (a b : Fin (k+1)) (forward : a≤b) :
    ∃p : Leg G pts (c.anchor.get a) (c.anchor.get b),p.cost=stamp a-stamp b := by
  induction b using Fin.induction with
  | zero =>
    obtain rfl : a=0 := Fin.ext (Nat.eq_zero_of_le_zero forward)
    exact ⟨stationary _,by simp⟩
  | succ j ih =>
    rcases eq_or_lt_of_le forward with rfl|strict
    · exact ⟨stationary _,by simp⟩
    · obtain ⟨path,price⟩ := ih (show a≤j.castSucc from Nat.lt_succ_iff.mp strict)
      exact ⟨join path (c.between j),by rw [NativeCertificateTrace.join_cost,price,timed];ring⟩

variable (keep : Fin (d+1)→Fin (k+1)) (ordered : Monotone keep)
    (anchors : Vector A (d+1)) (connector : ∀i,Leg G pts (anchors.get i) (c.anchor.get (keep i)))
    (amount : Fin (d+1)→ℝ≥0) (actual : ∀i,(connector i).cost=(amount i:ℝ))
    (spare : Vector ℝ (d+1)) (positive : ∀i,0≤spare.get i)

include timed ordered in
theorem segment (i : Fin d) : ∃p : Leg G pts (c.anchor.get (keep i.castSucc)) (c.anchor.get (keep i.succ)),p.cost=stamp (keep i.castSucc)-stamp (keep i.succ) := interval c stamp timed (keep i.castSucc) (keep i.succ) (ordered (Fin.castSucc_le_succ i))
def leg (i : Fin d) : Leg G pts (anchors.get i.castSucc) (anchors.get i.succ) :=
  join (join (connector i.castSucc) (Classical.choose (segment c stamp timed keep ordered i))) (connector i.succ).back

def cost (i : Fin d) : ℝ := (amount i.castSucc:ℝ)+(stamp (keep i.castSucc)-stamp (keep i.succ))+(amount i.succ:ℝ)
include actual in
theorem priced (i : Fin d) : (leg c stamp timed keep ordered anchors connector i).cost=cost stamp keep amount i := by
  unfold leg cost
  simp only [NativeCertificateTrace.join_cost,show (connector i.succ).back.cost=(connector i.succ).cost from rfl,actual,Classical.choose_spec (segment c stamp timed keep ordered i)]

def packet : Children G pts d := ⟨anchors,spare,positive,leg c stamp timed keep ordered anchors connector⟩
def numeric : NativeNumericalNeighbors.Numeric A d := ⟨anchors,spare,cost stamp keep amount⟩

include actual in
theorem issued (f : NativeClockMachine.Frame w) (bits : Vector Bool (d+1)) (i : Fin (d+1)) (z : ℝ) :
    NativeNumericalNeighbors.messages (numeric stamp keep anchors amount spare) f bits i z=
      NativeColdPhysical.messages (packet c stamp timed keep ordered anchors connector spare positive) f bits i z :=
  NativeNumericalNeighbors.actual _ _ rfl rfl (fun j => (priced c stamp timed keep ordered anchors connector amount actual j).symm) f bits i z

theorem debits (amount : Fin (d+1)→ℝ≥0) :
    (∑i : Fin d,(amount i.castSucc:ℝ))+(∑i : Fin d,(amount i.succ:ℝ))≤2*(∑i : Fin (d+1),(amount i:ℝ)) := by
  let f (i : Fin (d+1)) : ℝ := amount i
  have convert {n : Nat} (g : Fin n→ℝ) : (∑i,g i)=(List.ofFn g).sum := by
    rw [List.ofFn_eq_map,←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  have l := congrArg List.sum (List.ofFn_succ_last (f:=f))
  have r := congrArg List.sum (List.ofFn_succ (f:=f))
  simp only [List.sum_append,List.sum_cons,List.sum_nil,add_zero] at l r
  change (∑i : Fin d,f i.castSucc)+(∑i : Fin d,f i.succ)≤2*(∑i,f i)
  simp only [convert]
  have last : 0≤f (Fin.last d) := (amount _).coe_nonneg
  have first : 0≤f 0 := (amount _).coe_nonneg
  linarith

include actual in
theorem budget :
    (∑i : Fin d,((packet c stamp timed keep ordered anchors connector spare positive).between i).cost)≤
      stamp (keep 0)-stamp (keep (Fin.last d))+2*(∑i : Fin (d+1),(amount i:ℝ)) := by
  change (∑i : Fin d,(leg c stamp timed keep ordered anchors connector i).cost)≤_
  simp only [priced c stamp timed keep ordered anchors connector amount actual,cost,Finset.sum_add_distrib]
  have tel := NativeDiscoveryPackets.telescope (fun i => stamp (keep i))
  change (∑i : Fin d,(stamp (keep i.castSucc)-stamp (keep i.succ)))=_ at tel
  rw [tel]
  linarith [debits amount]

include timed in
theorem backwards (a b : Fin (k+1)) (forward : a≤b) : stamp b≤stamp a := by
  obtain ⟨p,paid⟩ := interval c stamp timed a b forward
  have nn : 0≤p.cost := add_nonneg p.horizontal.coe_nonneg p.vertical.coe_nonneg
  linarith

include actual in
theorem bounded {bound : ℝ} (total : (∑i,(c.between i).cost)≤bound) :
    (∑i : Fin d,((packet c stamp timed keep ordered anchors connector spare positive).between i).cost)≤
      bound+2*(∑i : Fin (d+1),(amount i:ℝ)) := by
  simp only [timed,NativeDiscoveryPackets.telescope] at total
  have left := backwards c stamp timed 0 (keep 0) (Fin.zero_le _)
  have right := backwards c stamp timed (keep (Fin.last d)) (Fin.last k) (Fin.le_last _)
  have result := budget c stamp timed keep ordered anchors connector amount actual spare positive
  linarith

end UndirectedSSSP.NativeDiscoveryReanchor

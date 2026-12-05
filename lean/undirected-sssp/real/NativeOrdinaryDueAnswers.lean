import NativeOrdinaryDueOrigins

/-! The single distributed run publishes every exact original label.
Well-founded induction uses the finite rank of the original vertex price. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryDueAnswers
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchDispatch (distance)
open NativeOrdinarySuffixPublication (Settled)
set_option maxHeartbeats 1600000
variable {n m h : Nat} (P : Input n m h)

private def lower (y : Fin n) := Finset.univ.filter (fun x : Fin n => distance P x<distance P y)

private theorem rank_lt {x y : Fin n} (lt : distance P x<distance P y) : (lower P x).card<(lower P y).card := by
  apply Finset.card_lt_card
  apply lt_of_le_of_ne
  · intro z hit
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hit).2.trans lt⟩
  · intro eq
    have mem : x∈lower P y := Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩
    rw [←eq] at mem
    exact lt_irrefl _ (Finset.mem_filter.mp mem).2

theorem settled (y : Fin n) : Settled P y := by
  induction y using (measure (fun x => (lower P x).card)).wf.induction with
  | h y ih =>
    intro k i own
    obtain ⟨z,w,root,path,total⟩ := NativeOrdinaryLightSuffix.suffix P y
    have bound : distance P z≤distance P y := (le_add_of_nonneg_right (zero_le w)).trans_eq total
    have captured := NativeOrdinaryDueOrigins.capture P z k i ((NativeOrdinaryLightSuffix.Light.owner P path).trans own)
      root (fun v lt => ih v (rank_lt P (lt.trans_le bound)))
    exact NativeOrdinarySuffixPublication.finish P k i z y w path total own captured

theorem shortest (y : Fin n) : (NativeOrdinaryOutputAgenda.labels P).get y=distance P y := by
  by_cases silent : NativeSmallBranchMetrics.radius P y=0
  · exact (NativeOrdinaryOutputAgenda.terminal P y silent).trans (NativeOrdinaryDueOrigins.zero_distance P y silent).symm
  · obtain ⟨k,i,own⟩ := NativeOrdinaryPacketLocations.locate P y (lt_of_le_of_ne (zero_le _) (Ne.symm silent))
    obtain ⟨book⟩ := NativeOrdinaryRetiredArchive.returned P k i
    obtain ⟨cp,atY,paid⟩ := (settled P y k i own).2 book
    simpa only [atY] using NativeOrdinaryLightWords.published P k i book cp paid

end UndirectedSSSP.NativeOrdinaryDueAnswers

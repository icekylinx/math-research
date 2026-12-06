import NativeOrdinaryDistributedWaiting

/-! Pay a full outer width for each failed probe whose two surviving
endpoint keys reach the frame's nominal time. The remaining count records
the exact overdue intervals of this ticket in the resulting physical bank. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryWaitingDebits
open NativeClockGaps (Anchors)
open NativeGapRelease (Children bank)
open NativeCappedWaitingPotential (endpoints unit total value atCap)
open NativeColdOrder (Item)
open NativeCappedProbeCounts (cold)
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeOrdinaryDistributedSweep (Shared Memo Cache)
open NativeOrdinaryWorldReplay (view)
open NativeOrdinaryDistributedWaiting (balance)
open OriginalOutput (Graph)
open scoped NNReal
variable {A V I M : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V} {zone : NativeColdIntervals.Range h}
variable (bands : NativeColdBands.Children zone k) (c : Children G pts k) (prices : A→ℝ) (w t : ℝ)

def past : Item M h k→Nat
  | .hot _ _ => 0
  | .cold r => match endpoints bands r with
    | none => 1
    | some (i,j) => if t≤min (prices (c.anchor.get i)) (prices (c.anchor.get j)) then 0 else 1

theorem charge (xs : List (Item M h k)) (pos : 0≤w) :
    (cold xs:ℝ)*w+total bands c prices w (t+w) xs≤total bands c prices w t xs+
      ((xs.map (past bands c prices t)).sum:ℝ)*w := by
  induction xs with
  | nil => simp [cold,total]
  | cons x xs ih =>
    cases x with
    | hot i mem => simpa only [cold,List.map_cons,List.sum_cons,total,value,past,zero_add] using ih
    | cold r =>
      have piece : w+value (M:=M) bands c prices w (t+w) (.cold r)≤
          value (M:=M) bands c prices w t (.cold r)+(past (M:=M) bands c prices t (.cold r):ℝ)*w := by
        cases found : endpoints bands r with
        | none => simp [value,past,found]
        | some e =>
          rcases e with ⟨i,j⟩
          by_cases high : t≤min (prices (c.anchor.get i)) (prices (c.anchor.get j))
          · simp only [value,past,found,Option.map_some,Option.getD_some,ite_eq_left high,Nat.cast_zero,zero_mul,add_zero]
            exact (NativeCappedWaitingPotential.spent c prices w t i j (high.trans (min_le_left ..)) (high.trans (min_le_right ..)) pos).le
          · have lower := NativeCappedWaitingPotential.mono bands c (old:=prices) (new:=prices) (t:=t) (fun _ => le_rfl) (le_add_of_nonneg_right pos) (w:=w) [.cold (M:=M) r]
            simp only [total,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,add_zero] at lower
            simp only [past,found,ite_eq_right high,Nat.cast_one,one_mul]
            linarith
      simp only [cold,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,total] at ih ⊢
      linarith

variable {n m b : Nat} (P : Input n m b) (r : Packet P) (saved : r∈rows P)
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "layout" => NativeOrdinaryPieceGeometry.bands P r saved
local notation "frame" => NativeOrdinaryExteriorHistory.frame P r saved
local notation "task" => NativeOrdinaryDistributedSweep.compile P r saved

def late (j : Nat) (cache : Cache P r saved) (s : Shared P) :=
  (cache.items.map (past layout (plan).gaps (atCap (frame j) (view P r s)) (frame j).nominal)).sum

theorem next (j : Nat) (cache : Cache P r saved) (s : Shared P) :
    (cold cache.items:ℝ)*(plan).width+balance P r saved (j+1) cache s≤balance P r saved j cache s+
      (late P r saved j cache s:ℝ)*(plan).width := by
  let f := frame j
  have bill := charge layout (plan).gaps (atCap f (view P r s)) (plan).width f.nominal cache.items (plan).positive.le
  have time : (frame (j+1)).nominal=f.nominal+(plan).width := by change ((j+1:Nat):ℝ)*_=((j:ℝ)*_)+_;push_cast;ring
  unfold balance late
  rw [time]
  change _+(total layout (plan).gaps (atCap f (view P r s)) _ _ _+_)≤_
  linarith

end UndirectedSSSP.NativeOrdinaryWaitingDebits

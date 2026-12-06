import NativeAssignedRegularWords
import NativeSoftBodyFrameRanks

/-! Build the first-pass absolute leaf-rank directory from the numeric
packet counts. One traversal of the cached layout emits a word at each
possible old tick. This pass never consults a semantic frame or an
endpoint list while visiting an old fork. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedRegularRanks
open NativeCappedForest (ClockTree)
open NativeSoftBodyEulerWords (Layout interval prepare)
open NativePhysicalExtremes (Position site)
open NativeScopedPlacements (assemble fronts backs lefts rights)
open NativeAssignedRegularBuild (count readCounts Input)
open NativeSoftBodyFrameRanks (Pass walk table)
open NativeFiberRefinement (depth)
open AffordablePlacement (span)
open OrderedCuts (rank)

def walkRanks : {t : ClockTree}→Layout t→(Nat→Nat)→Nat→Nat→List Nat→Pass
  | _,.leaf _,_,_,start,acc => ⟨start+1,start::start::start::acc⟩
  | _,.fork l _ r size _,saved,base,start,acc =>
    let a := walkRanks l saved (base+1) (start+2^depth (saved base)) (start::acc)
    let b := walkRanks r saved (base+interval l+2) a.next a.words
    ⟨b.next+2^depth (saved (base+size)),b.next::b.words⟩

theorem exact_scan (t : ClockTree) (xs : List (Position t)) (saved : Nat→Nat) (base start : Nat) (acc : List Nat)
    (known : ∀tick,tick≤span t→saved (base+tick)=count xs tick) :
    walkRanks (prepare t) saved base start acc=walk (assemble t xs) start acc := by
  induction t generalizing base start acc with
  | vertex => rfl
  | join l w r il ir =>
    have low : ∀k,k≤span l→saved (base+1+k)=count (xs.filterMap lefts) k := by
      intro k ok
      rw [show base+1+k=base+(k+1) by omega,known _ (by simp only [span];omega)]
      exact NativeAssignedRegularBuild.left_count xs k ok
    have high : ∀k,k≤span r→saved (base+interval (prepare l)+2+k)=count (xs.filterMap rights) k := by
      intro k ok
      rw [NativeSoftBodyEulerWords.interval_exact,show base+span l+2+k=base+(k+span l+2) by omega,
        known _ (by simp only [span];omega)]
      exact NativeAssignedRegularBuild.right_count xs k ok
    have lo := (known 0 (Nat.zero_le _)).trans (NativeAssignedRegularBuild.first_count xs)
    have hi := (known _ le_rfl).trans (NativeAssignedRegularBuild.last_count xs)
    simp only [Nat.add_zero] at lo
    simp only [prepare,walkRanks,assemble,walk,NativeExtremeGroups.group,NativeFiberRefinement.leaves,List.length_map]
    rw [il _ _ _ _ low,ir _ _ _ _ high,lo]
    simp only [NativeSoftBodyEulerWords.interval_exact]
    rw [show base+(span l+span r+3)=base+span (.join l w r) from rfl,hi]

def starts (t : ClockTree) (rows : List (Input t)) : Array Nat :=
  let counts := (NativeSoftBodyPortOrdinals.build rows).counts
  (walkRanks (prepare t) (readCounts counts) 0 0 []).words.reverse.toArray

theorem exact_starts (t : ClockTree) (rows : List (Input t)) (xs : List (Position t))
    (same : rows.map (fun r => r.2.val)=xs.map Position.tick) :
    starts t rows=table (assemble t xs) := by
  dsimp only [starts,table]
  rw [exact_scan t xs _ 0 0 []]
  intro k ok
  have within : k<span t+1 := Nat.lt_succ_of_le ok
  simp only [Nat.zero_add,readCounts,dite_eq_left within,NativeSoftBodyPortOrdinals.total]
  exact NativeAssignedRegularBuild.count_agrees t rows xs same ⟨k,within⟩

end UndirectedSSSP.NativeAssignedRegularRanks

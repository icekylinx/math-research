import NativeCutPatches
import TransferAccounting
import SSSP.WarmCursor

/-! The warm-depth sweep on the native address tree (§9). The stored child
widths choose a largest child, breaking ties to the left. Within a heavy path,
every hanging region beyond the warm prefix reads one actual tagged cut from
the callback's exit cell. -/

noncomputable section

namespace UndirectedSSSP.NativeWarmPaths

open MarkTree (Site)
open NativeCuts (Cut)
open NativeCutPatches (Width Index Path Visit)
open NativePassiveDeltas (leaves ordinal_lt)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

variable {tree : MarkTree.Tree ℝ}

/-- One maximal heavy path, retaining the native child directions. -/
inductive Spine : MarkTree.Tree ℝ → Type where
  | leaf (mark : Bool) : Spine (.vertex mark)
  | left {l r w} (child : Spine l) : Spine (.join l w r)
  | right {l r w} (child : Spine r) : Spine (.join l w r)

def spine : {g : MarkTree.Tree ℝ} → Index g → Spine g
  | _,.leaf mark => .leaf mark
  | _,.node lw rw l r =>
    if rw.count ≤ lw.count then .left (spine l) else .right (spine r)

/-- Number of ordinary branching depths on the path. -/
def Spine.width : {g : MarkTree.Tree ℝ} → Spine g → Nat
  | _,.leaf _ => 0
  | _,.left p => p.width+1
  | _,.right p => p.width+1

/-- Branch depths start at one. The terminal central site has the extra
coordinate just beyond all branching depths. -/
def Spine.position : {g : MarkTree.Tree ℝ} → Spine g → Site g → Nat
  | _,.leaf _,.vertex _ => 1
  | _,.left p,.left x => p.position x+1
  | _,.left _,.right _ => 1
  | _,.right _,.left _ => 1
  | _,.right p,.right x => p.position x+1

def Spine.depth (p : Spine tree) (x : Site tree) := min (p.position x) p.width

/-- Read the one LCA cut for all hanging regions deeper than the exit.
A left exit uses the open lower cut, a right exit its tagged right cut. -/
def Spine.suffixCut : {g : MarkTree.Tree ℝ} → Spine g → Path g → Option (Cut ℝ)
  | _,.leaf _,.leaf _ _ => none
  | _,.left p,.left _ _ _ child => p.suffixCut child
  | _,.left _,.right cell _ _ _ => some cell.rightCut
  | _,.right _,.left cell _ _ _ => some (NativeSchedule.lowerCut cell.lower)
  | _,.right p,.right _ _ _ child => p.suffixCut child

theorem deeper_cut (p : Spine tree) (path : Path tree) (x : Site tree)
    (deeper : p.position path.site < p.position x) :
    p.suffixCut path = some (path.cuts x) := by
  induction p with
  | leaf m => cases path; cases x; simp [Spine.position,Path.site] at deeper
  | left p ih =>
    cases path with
    | left cell lw rw child =>
      cases x with
      | left x => exact ih child x (Nat.lt_of_succ_lt_succ deeper)
      | right _ => simp [Path.site,Spine.position] at deeper
    | right cell lw rw child =>
      cases x with
      | left _ => rfl
      | right _ => simp [Path.site,Spine.position] at deeper
  | right p ih =>
    cases path with
    | left cell lw rw child =>
      cases x with
      | left _ => simp [Path.site,Spine.position] at deeper
      | right _ => rfl
    | right cell lw rw child =>
      cases x with
      | left _ => simp [Path.site,Spine.position] at deeper
      | right x => exact ih child x (Nat.lt_of_succ_lt_succ deeper)

/-- Project the actual fired visits to the branching depths of their native addresses. A central callback warms every ordinary branching depth. -/
def timeline (p : Spine tree) (events : List (Visit tree)) : WarmDepths.Sweep :=
  WarmDepths.run (events.map fun v => p.depth v.path.site)

/-- At the actual callback, every cold hanging region uses the same physical
cut, including its open/closed bit. The extra terminal coordinate is handled
by `deeper_cut` even at the deepest branching node. -/
theorem cold_suffix (p : Spine tree) (past : List (Visit tree)) (event : Visit tree)
    (future : List (Visit tree)) {v : WarmDepths.Visit}
    (current : (timeline p (past ++ event::future)).visits[past.length]? = some v)
    (x : Site tree) (cold : v.limit < p.depth x) :
    p.suffixCut event.path = some (event.reading.cut x) := by
  let project := fun e : Visit tree => p.depth e.path.site
  have found : (WarmDepths.run (past.map project ++ project event::future.map project)).visits[
      (past.map project).length]? = some v := by
    simpa only [timeline,List.map_append,List.map_cons,List.length_map,project] using current
  have behind := WarmDepths.cold_deeper (past.map project) (project event) (future.map project) found cold
  apply deeper_cut
  dsimp [project,Spine.depth] at behind
  omega

/-- The root path's sweep for the literal dynamic plan branch and fired
address sequence. Its callback count agrees with the native execution.
Opening and closing the warm interval together enumerate at most two
positions per static branching node on this heavy path. -/
theorem run_work {σ : Type*} {lo : ℝ} {hi : Cut ℝ} (plan : NativeSchedule.Plan σ tree lo hi)
    (idx : Index tree) (serial : Nat) (state : σ) :
    let fired := (NativeCutPatches.run plan idx serial state).2
    let p := spine idx
    let sweep := timeline p fired
    sweep.visits.length = (NativeSchedule.run plan serial state).2.length ∧
      sweep.entries.length + sweep.releases.length ≤ 2*p.width := by
  let fired := (NativeCutPatches.run plan idx serial state).2
  let p := spine idx
  let depths := fired.map fun v => p.depth v.path.site
  have eq := congrArg (fun a : σ × List (NativeSchedule.Reading tree) => a.2.length)
    (NativeCutPatches.run_exact plan idx serial state)
  change (fired.map Visit.reading).length = _ at eq
  have small : WarmDepths.peak depths ≤ p.width := by
    apply WarmDepths.peak_le
    intro d member
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp member
    exact Nat.min_le_right _ _
  obtain ⟨enters,leaves⟩ := WarmDepths.transition_work depths
  change (WarmDepths.run depths).visits.length = _ ∧ _ ≤ _
  rw [WarmDepths.visits_length]
  constructor
  · simpa only [depths,List.length_map] using eq
  · change (WarmDepths.run depths).entries.length + (WarmDepths.run depths).releases.length ≤ 2*p.width
    rw [enters,leaves]
    omega

/-- Enumerate native DFS intervals of the light children through which a
callback descends. Together with the root interval these name its path owners. -/
def lightChildren : {g : MarkTree.Tree ℝ} → Index g → Site g → Nat → List (Nat × Nat)
  | _,.leaf _,.vertex _,_ => []
  | _,.node lw rw l _,.left x,lo =>
    let tail := lightChildren l x lo
    if rw.count ≤ lw.count then tail else (lo,lo+lw.count)::tail
  | _,.node lw rw _ r,.right x,lo =>
    let start := lo+lw.count
    let tail := lightChildren r x start
    if rw.count ≤ lw.count then (start,start+rw.count)::tail else tail

private theorem log_mono {x y : Nat} (positive : 0 < x) (le : x ≤ y) : x.log2 ≤ y.log2 :=
  (Nat.le_log2 (positive.trans_le le).ne').mpr ((Nat.log2_self_le positive.ne').trans le)

theorem light_count (idx : Index tree) (x : Site tree) (lo : Nat) :
    (lightChildren idx x lo).length ≤ (leaves tree).log2 := by
  induction idx generalizing lo with
  | leaf m => cases x; exact Nat.zero_le _
  | @node l r w lw rw il ir hl hr =>
    have lp := (Nat.zero_le _).trans_lt (ordinal_lt (MarkTree.root l))
    have rp := (Nat.zero_le _).trans_lt (ordinal_lt (MarkTree.root r))
    cases x with
    | left x =>
      have sub := hl x lo
      by_cases leftHeavy : rw.count ≤ lw.count
      · simpa only [lightChildren,leftHeavy,ite_true,leaves] using
          sub.trans (log_mono lp (Nat.le_add_right (leaves l) (leaves r)))
      · have half : 2*leaves l ≤ leaves l+leaves r := by rw [lw.exact_count,rw.exact_count] at leftHeavy; omega
        have drop := TransferAccounting.halve lp half
        simp only [lightChildren,leftHeavy,ite_false,List.length_cons,leaves]
        omega
    | right x =>
      have sub := hr x (lo+lw.count)
      by_cases leftHeavy : rw.count ≤ lw.count
      · have half : 2*leaves r ≤ leaves l+leaves r := by rw [lw.exact_count,rw.exact_count] at leftHeavy; omega
        have drop := TransferAccounting.halve rp half
        simp only [lightChildren,leftHeavy,ite_true,List.length_cons,leaves]
        omega
      · simpa only [lightChildren,leftHeavy,ite_false,leaves] using
          sub.trans (log_mono rp (Nat.le_add_left (leaves r) (leaves l)))

/-- Each maximal heavy path ends at one native leaf. Store its number of
branch positions at that leaf. On a light edge the accumulator restarts. -/
def widths : {g : MarkTree.Tree ℝ} → Index g → Nat → MarkTree.Label Nat
  | _,.leaf _,depth => .leaf depth
  | _,.node lw rw l r,depth =>
    if rw.count ≤ lw.count then .join (widths l (depth+1)) (widths r 0)
    else .join (widths l 0) (widths r (depth+1))

def widthSum : MarkTree.Label Nat → Nat
  | .leaf n => n
  | .join l r => widthSum l + widthSum r

/-- Over all maximal paths each native branching node pays for one depth. -/
theorem total_width (idx : Index tree) (prior : Nat) :
    widthSum (widths idx prior) + 1 = prior + leaves tree := by
  induction idx generalizing prior with
  | leaf m => rfl
  | node lw rw l r il ir =>
    simp only [widths,leaves]
    split <;> simp only [widthSum]
    · have := il (prior+1); have := ir 0; omega
    · have := il 0; have := ir (prior+1); omega

end UndirectedSSSP.NativeWarmPaths

import NativeWarmGrid
import HeapThresholdDrain

/-! Tentative warm-region priorities and constant-comparison correction. The inspected
on-stack records come from the literal native path. A rejected tentative minimum and
any still-rejected decrease lie in at most three consecutive nominal cells. -/

noncomputable section

namespace UndirectedSSSP.NativeWarmCorrection

open NativeCuts (Cut Slice)
open NativeSchedule (Plan lowerCut)
open NativeCutPatches (Path Visit Index)
open NativeWarmPaths (Spine)
open NativeWarmProjection (project projected)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

structure Record where
  cell : Slice ℝ
  leftGroup : Bool
  rightDispatch : Bool

/-- A left hanging group precedes the heavy continuation. A matching group, on
either side, may use the whole current slice for descent. -/
def stack : {g : MarkTree.Tree ℝ} → Spine g → Path g → List Record
  | _,.leaf _,.leaf _ _ => []
  | _,.left p,.left cell _ _ child => ⟨cell,false,false⟩ :: stack p child
  | _,.left _,.right cell _ _ _ => [⟨cell,false,true⟩]
  | _,.right _,.left cell _ _ _ => [⟨cell,true,true⟩]
  | _,.right p,.right cell _ _ child => ⟨cell,true,true⟩ :: stack p child

def Record.dispatch (r : Record) : Cut ℝ := r.cell.admission r.rightDispatch

def tentative (leftGroup : Bool) (width value : ℝ) := if leftGroup then value-width else value

structure Located (r : Record) (price : ℝ) (projection : Cut ℝ) : Prop where
  occupied : r.cell.Contains price
  lower : r.cell.lower ≤ projection.endpoint
  upper : projection.endpoint ≤ r.cell.rightCut.endpoint
  sameRight : r.leftGroup = false → r.rightDispatch = true → projection = r.cell.rightCut

private theorem key_inside {σ : Type*} {tree : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ}
    (plan : Plan σ tree lo hi) (idx : Index tree) (serial : Nat) (state : σ)
    (v : Visit tree) (fired : v ∈ (NativeCutPatches.run plan idx serial state).2) :
    NativeSchedule.Contains lo hi v.event.key := by
  have eq := congrArg Prod.snd (NativeCutPatches.run_exact plan idx serial state)
  have member : v.reading ∈ (NativeSchedule.run plan serial state).2 := eq ▸ List.mem_map_of_mem fired
  exact (NativeSchedule.positioned plan serial state _ member).1

private theorem admits_le {c : Cut ℝ} {v : ℝ} (ok : c.Admits v) : v ≤ c.endpoint := by
  cases closed : c.closed with
  | false => exact (lt_of_not_ge (by simpa [Cut.Admits,closed] using ok)).le
  | true => simpa [Cut.Admits,closed] using ok

private theorem nonempty {cell : Slice ℝ} {z : ℝ} (inside : cell.Contains z) :
    cell.lower ≤ cell.rightCut.endpoint :=
  inside.1.trans (admits_le inside.2)

/-- Any active frame inspected for the winner contains the actual callback key. The
projected exit remains between that frame's true endpoints. -/
theorem stack_located {σ : Type*} {tree : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ}
    (plan : Plan σ tree lo hi) (idx : Index tree) (p : Spine tree) (serial : Nat) (state : σ) :
    ∀ v ∈ (NativeCutPatches.run plan idx serial state).2, ∀ r ∈ stack p v.path,
      Located r v.event.key (projected p v).cut := by
  classical
  induction plan generalizing state serial with
  | skip => simp [NativeCutPatches.run]
  | choose _ _ ih => exact ih state idx p serial state
  | leaf =>
    intro v _ r inside
    cases p
    cases v with
    | mk event path => cases path; cases inside
  | @cell l r cell left right il ir =>
    cases idx with
    | node lw rw li ri =>
      let early := NativeCutPatches.run left li serial state
      let start := serial+early.2.length
      let late := NativeCutPatches.run right ri start early.1
      intro v fv
      change v∈early.2.map (Visit.left cell lw rw) ++ late.2.map (Visit.right cell lw rw) at fv
      rcases List.mem_append.mp fv with earlier | later
      · obtain ⟨a,member,rfl⟩ := List.mem_map.mp earlier
        have on := key_inside left li serial state a member
        cases p with
        | left p =>
          obtain ⟨low,high⟩ := NativeWarmProjection.run_bounds left li p serial state a member
          intro rec seen
          rcases List.mem_cons.mp seen with rfl | further
          · exact ⟨on,ProxyCalendar.endpoint_mono low,ProxyCalendar.endpoint_mono high,by simp⟩
          · exact il li p serial state a member rec further
        | right p =>
          intro rec seen
          obtain rfl : rec=⟨cell,true,true⟩ := List.mem_singleton.mp seen
          exact ⟨on,le_rfl,nonempty on,by simp⟩
      · obtain ⟨a,member,rfl⟩ := List.mem_map.mp later
        have on := key_inside right ri start early.1 a member
        cases p with
        | left p =>
          intro rec seen
          obtain rfl : rec=⟨cell,false,true⟩ := List.mem_singleton.mp seen
          exact ⟨on,nonempty on,le_rfl,fun _ _ => rfl⟩
        | right p =>
          obtain ⟨low,high⟩ := NativeWarmProjection.run_bounds right ri p start early.1 a member
          intro rec seen
          rcases List.mem_cons.mp seen with rfl | further
          · exact ⟨on,ProxyCalendar.endpoint_mono low,ProxyCalendar.endpoint_mono high,by simp⟩
          · exact ir ri p start early.1 a member rec further
  | within _ _ _ ih => exact ih idx p serial state
  | next first _ second il ir =>
    let before := NativeCutPatches.run first idx serial state
    intro v atVisit
    rcases List.mem_append.mp atVisit with earlier | later
    · exact il idx p serial state v earlier
    · exact ir idx p (serial+before.2.length) before.1 v later

/-- An actually qualifying group cannot be hidden above the projected observer:
comparing the tentative scalar with that endpoint suffices, including equality. -/
theorem no_hidden {r : Record} {key : ℝ} {projection : Cut ℝ} (located : Located r key projection)
    (value : ℝ) (qualifies : r.dispatch.Admits value) :
    tentative r.leftGroup r.cell.width value ≤ projection.endpoint := by
  cases side : r.leftGroup with
  | false =>
    change value ≤ projection.endpoint
    cases right : r.rightDispatch with
    | false =>
      have before : ¬ r.cell.lower ≤ value := by simpa [Record.dispatch,Slice.admission,right,Cut.Admits] using qualifies
      exact (lt_of_not_ge before).le.trans located.lower
    | true =>
      rw [located.sameRight side right]
      exact admits_le (by simpa [Record.dispatch,Slice.admission,right] using qualifies)
  | true =>
    change value-r.cell.width ≤ projection.endpoint
    have lower := r.cell.start_le.trans located.lower
    cases right : r.rightDispatch with
    | true =>
      have passed : r.cell.rightCut.Admits value := by simpa [Record.dispatch,Slice.admission,right] using qualifies
      have stop := lt_of_not_ge (r.cell.below_nominal_end passed)
      linarith
    | false =>
      have before : ¬ r.cell.lower ≤ value := by simpa [Record.dispatch,Slice.admission,right,Cut.Admits] using qualifies
      have width := lt_of_not_ge (r.cell.below_nominal_end located.occupied.2)
      have start := r.cell.start_le.trans located.occupied.1
      linarith [lt_of_not_ge before,located.lower]

private theorem remaining_above {r : Record} {key : ℝ} {projection : Cut ℝ}
    (located : Located r key projection) {value : ℝ} (failed : ¬ r.dispatch.Admits value) : r.cell.nominal ≤ value := by
  by_contra! small
  apply failed
  cases finer : r.rightDispatch with
  | false =>
    change (r.cell.admission _).Admits _
    simpa [Slice.admission,finer,Cut.Admits] using small.trans_le r.cell.start_le
  | true =>
    have admits := r.cell.rightCut.downward (small.le.trans (r.cell.start_le.trans located.occupied.1)) located.occupied.2
    simpa [Record.dispatch,Slice.admission,finer] using admits

/-- The nominal lower cell coordinate of a promising winner and of every following
reduced key beyond the saved cut is found with two boundary comparisons. -/
def locate (a w value : ℝ) : ℝ :=
  if value < a+w then a else if value < a+w+w then a+w else a+w+w

theorem locate_correct {a w value : ℝ} (positive : 0 < w) (lo : a ≤ value) (hi : value ≤ a+w+w) :
    let lower := locate a w value
    lower ≤ value ∧ value < lower+w ∧ (lower=a ∨ lower=a+w ∨ lower=a+w+w) := by
  unfold locate
  split
  · rename_i before
    exact ⟨lo,before,.inl rfl⟩
  · rename_i next
    split
    · rename_i before
      exact ⟨le_of_not_gt next,before,.inr (.inl rfl)⟩
    · rename_i last
      exact ⟨le_of_not_gt last,by linarith,.inr (.inr rfl)⟩

theorem on_stack {r : Record} {key : ℝ} {projection : Cut ℝ} (located : Located r key projection)
    {prior value : ℝ} (promising : tentative r.leftGroup r.cell.width prior ≤ projection.endpoint)
    (decreased : value ≤ prior) (failed : ¬ r.dispatch.Admits value) :
    let a := locate r.cell.nominal r.cell.width value
    a ≤ value ∧ value < a+r.cell.width ∧
      (a=r.cell.nominal ∨ a=r.cell.nominal+r.cell.width ∨ a=r.cell.nominal+r.cell.width+r.cell.width) := by
  have starts := r.cell.start_le.trans located.occupied.1
  have ends := lt_of_not_ge (r.cell.below_nominal_end located.occupied.2)
  have positive : 0 < r.cell.width := by linarith
  have endBound := located.upper.trans r.cell.right_le
  apply locate_correct positive (remaining_above located failed)
  cases side : r.leftGroup <;> simp [tentative,side] at promising <;> linarith

/-- A deeper group's actual LCA cut is the projected exit, even though its own
static branch does not occur on the observer's active stack. -/
theorem cold_cut {g : MarkTree.Tree ℝ} (p : Spine g) (v : Visit g) (x : MarkTree.Site g)
    (deeper : p.position v.path.site < p.position x) : (projected p v).cut = v.reading.cut x := by
  have physical := NativeWarmPaths.deeper_cut p v.path x deeper
  have same := (NativeWarmProjection.project_cut p v.path v.event.key).trans physical
  change (projected p v).exitCut = some (v.reading.cut x) at same
  cases side : (projected p v).region <;> simp [NativeWarmProjection.Position.exitCut,side] at same <;> assumption

theorem off_stack {g : MarkTree.Tree ℝ} (p : Spine g) (v : Visit g) (x : MarkTree.Site g)
    (deeper : p.position v.path.site < p.position x) (leftGroup : Bool) {width prior value : ℝ}
    (positive : 0 < width) (promising : tentative leftGroup width prior ≤ (projected p v).cut.endpoint)
    (decreased : value ≤ prior) (failed : ¬ (v.reading.cut x).Admits value) :
    let t := (projected p v).cut.endpoint
    t ≤ value ∧ (if leftGroup then value ≤ t+width else value=t) ∧
      ((locate t width value) ≤ value ∧ value < locate t width value + width) := by
  rw [← cold_cut p v x deeper] at failed
  let cut := (projected p v).cut
  have lower : cut.endpoint ≤ value := by
    by_contra! below
    apply failed
    cases closed : cut.closed <;> simp [Cut.Admits,← show cut=(projected p v).cut from rfl,closed,below.le,not_le.mpr below]
  have window : value ≤ cut.endpoint + width := by
    cases leftGroup <;> simp [tentative] at promising <;> dsimp only [cut] <;> linarith
  obtain ⟨lo,hi,_⟩ := locate_correct positive lower (show value ≤ cut.endpoint+width+width by linarith)
  refine ⟨lower,?_,lo,hi⟩
  cases leftGroup with
  | false =>
    have up : prior ≤ cut.endpoint := promising
    exact le_antisymm (decreased.trans up) lower
  | true => exact window

end UndirectedSSSP.NativeWarmCorrection

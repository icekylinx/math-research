import NativeSoftBodyFusedRegions
import NativeWarmBrackets

/-! Transfer chronology from a native log to any retained body without
renumbering its callbacks. Unary chains add depth to the physical spine.
They preserve the strict order of the exits of any two retained sites. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyProjectedTimeline
open NativeClockMachine (Frame)
open NativeCutPatches (Path Visit Index)
open NativeVirtualTree (View)
open NativeSoftBodyRestrictedObservation (Tracks)
open NativeSoftBodyFusedRegions (lift)
open NativeWarmProjection (project projected)
open NativeWarmPaths (Spine)
open NativeCuts (Cut)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

def physical : {g : MarkTree.Tree ℝ} → (v : View g) → Spine v.tree → Spine g
  | _,.leaf b,_ => .leaf b
  | _,.left v,p => .left (physical v p)
  | _,.right v,p => .right (physical v p)
  | .join _ w _,.fork a b,p => by
    change Spine (.join a.tree w b.tree) at p
    cases p with
    | left q => exact .left (physical a q)
    | right q => exact .right (physical b q)

private theorem pos (p : Spine g) (x : Site g) : 0<p.position x := by
  cases p <;> cases x <;> simp [Spine.position]

theorem depth_order (v : View g) (p : Spine v.tree) (x y : Site v.tree) :
    (physical v p).position (v.site x)<(physical v p).position (v.site y) ↔ p.position x<p.position y := by
  induction v with
  | leaf => cases p;cases x;cases y;exact Iff.rfl
  | left v ih | right v ih =>
    exact Nat.add_lt_add_iff_right.trans (ih p x y)
  | fork a b il ir =>
    cases p with
    | left q =>
      cases x with
      | left x =>
        cases y with
        | left y => exact Nat.add_lt_add_iff_right.trans ((il q x y).trans Nat.add_lt_add_iff_right.symm)
        | right y => exact iff_of_false (by change ¬ _+1<1;omega) (by change ¬ _+1<1;omega)
      | right x =>
        cases y with
        | left y =>
          have h := pos (physical a q) (a.site y)
          have j := pos q y
          exact iff_of_true (by change 1<_+1;omega) (by change 1<_+1;omega)
        | right y => exact Iff.rfl
    | right q =>
      cases x with
      | right x =>
        cases y with
        | right y => exact Nat.add_lt_add_iff_right.trans ((ir q x y).trans Nat.add_lt_add_iff_right.symm)
        | left y => exact iff_of_false (by change ¬ _+1<1;omega) (by change ¬ _+1<1;omega)
      | left x =>
        cases y with
        | right y =>
          have h := pos (physical b q) (b.site y)
          have j := pos q y
          exact iff_of_true (by change 1<_+1;omega) (by change 1<_+1;omega)
        | left y => exact Iff.rfl

theorem cut {v : View g} {a : Path g} {b : Path v.tree} (tracked : Tracks v a b) (spine : Spine v.tree) (key : ℝ) :
    (project (physical v spine) a key).cut=(project spine b key).cut := by
  induction tracked with
  | leaf => cases spine;rfl
  | unaryLeft _ ih | unaryRight _ ih => exact ih spine
  | forkLeft _ ih =>
    cases spine with
    | left p => exact ih p
    | right p => rfl
  | forkRight _ ih =>
    cases spine with
    | right p => exact ih p
    | left p => rfl

/-- The same original run supplies the monotone dispatch for a resident,
including two callbacks inside its matching child. -/
theorem dispatch {g : MarkTree.Tree ℝ} (v : View g) (group : NativeGroupCuts.Group v.tree)
    (plan : NativeSchedule.Plan σ g lo hi) (idx : Index g) (serial : Nat) (state : σ)
    {a b : Visit g} (pair : [a,b].Sublist (NativeCutPatches.run plan idx serial state).2)
    {x y : Path v.tree} (first : Tracks v a.path x) (last : Tracks v b.path y) :
    (group.dispatch x).Included (group.dispatch y) := by
  have all := (NativeGroupCuts.ordered plan idx (lift v group) serial state).sublist pair
  have step := (List.pairwise_cons.mp all).1 b List.mem_cons_self
  exact (NativeSoftBodyFusedRegions.projected first group).2 ▸ (NativeSoftBodyFusedRegions.projected last group).2 ▸ step

/-- The bracket may skip arbitrarily many callbacks belonging to other
bodies. The two keys come from the actual older and later native fires. -/
theorem bracket {g : MarkTree.Tree ℝ} (v : View g) (spine : Spine v.tree)
    (plan : NativeSchedule.Plan σ g lo hi) (idx : Index g) (serial : Nat) (state : σ)
    {a b c : Visit g} (order : [a,b,c].Sublist (NativeCutPatches.run plan idx serial state).2)
    {x y z : Path v.tree} (first : Tracks v a.path x) (middle : Tracks v b.path y) (last : Tracks v c.path z)
    (early : spine.position y.site<spine.position x.site) (late : spine.position y.site<spine.position z.site) :
    (project spine y b.event.key).cut.Admits a.event.key ∧ ¬(project spine y b.event.key).cut.Admits c.event.key := by
  have ij := (depth_order v spine y.site x.site).mpr early
  have jk := (depth_order v spine y.site z.site).mpr late
  rw [first.actual.1,middle.actual.1] at ij
  rw [middle.actual.1,last.actual.1] at jk
  have apart := NativeWarmBrackets.bracketed_keys plan idx (physical v spine) serial state order ij jk
  simpa only [projected,cut middle] using apart

end UndirectedSSSP.NativeSoftBodyProjectedTimeline

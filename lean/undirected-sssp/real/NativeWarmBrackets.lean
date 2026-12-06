import NativeWarmProjection
import NativeAlignment
import CompleteNativeGrid

/-! Physical keys around a shallower heavy-path exit (§9). A bracket in the
chronological native log places the actual tagged endpoint between the two
deeper callback keys. Distinct cells of a common compiled grid expose the
nominal boundary, including when its permanent cap is closed. -/

noncomputable section

namespace UndirectedSSSP.NativeWarmBrackets

open NativeCuts (Cut)
open NativeSchedule (Plan lowerCut clipped)
open NativeCutPatches (Path Visit Index)
open NativeWarmPaths (Spine)
open NativeWarmProjection (project projected Position)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

variable {tree : MarkTree.Tree ℝ}

private theorem key_inside {σ : Type*} {lo : ℝ} {hi : Cut ℝ} (plan : Plan σ tree lo hi)
    (idx : Index tree) (serial : Nat) (state : σ) (v : Visit tree)
    (fired : v ∈ (NativeCutPatches.run plan idx serial state).2) :
    NativeSchedule.Contains lo hi v.event.key := by
  have reads := congrArg Prod.snd (NativeCutPatches.run_exact plan idx serial state)
  have member : v.reading ∈ (NativeSchedule.run plan serial state).2 := by
    rw [← reads]
    exact List.mem_map_of_mem fired
  exact (NativeSchedule.positioned plan serial state _ member).1

/-- Compare the shallow exit's projection with the deeper observation's
physical key, which may differ from the deeper exit's own projection. -/
def Across (p : Spine tree) (a b : Visit tree) : Prop :=
  (p.position a.path.site < p.position b.path.site → ¬ (projected p a).cut.Admits b.event.key) ∧
  (p.position b.path.site < p.position a.path.site → (projected p b).cut.Admits a.event.key)

theorem run_across {σ : Type*} {lo : ℝ} {hi : Cut ℝ} (plan : Plan σ tree lo hi)
    (idx : Index tree) (p : Spine tree) (serial : Nat) (state : σ) :
    (NativeCutPatches.run plan idx serial state).2.Pairwise (Across p) := by
  classical
  induction plan generalizing serial state with
  | skip => exact .nil
  | choose _ _ ih => exact ih state idx p serial state
  | @leaf m lo hi bounds action =>
    cases fire : action.pending state with
    | none => simp [NativeCutPatches.run,fire]
    | some f => by_cases yes : NativeSchedule.Contains lo hi f.key <;> simp [NativeCutPatches.run,fire,yes]
  | @cell l r j left right hl hr =>
    cases idx with
    | node lw rw li ri =>
      let early := NativeCutPatches.run left li serial state
      let late := NativeCutPatches.run right ri (serial+early.2.length) early.1
      change ((early.2.map (Visit.left j lw rw)) ++ (late.2.map (Visit.right j lw rw))).Pairwise _
      cases p with
      | left path =>
        apply List.pairwise_append.mpr
        refine ⟨List.pairwise_map.mpr ?_,List.pairwise_map.mpr ?_,?_⟩
        · apply (hl li path serial state).imp
          intro a b h
          simpa only [Across,Visit.left,Path.site,Spine.position,projected,project,Position.deeper,
            Nat.add_lt_add_iff_right] using h
        · exact List.pairwise_of_forall fun a b => ⟨fun h => (Nat.lt_irrefl _ h).elim,fun h => (Nat.lt_irrefl _ h).elim⟩
        · intro a ha b hb
          obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
          obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
          constructor
          · intro impossible
            change path.position u.path.site+1 < 1 at impossible
            omega
          · intro _
            exact (key_inside left li serial state u hu).2
      | right path =>
        apply List.pairwise_append.mpr
        refine ⟨List.pairwise_map.mpr ?_,List.pairwise_map.mpr ?_,?_⟩
        · exact List.pairwise_of_forall fun a b => ⟨fun h => (Nat.lt_irrefl _ h).elim,fun h => (Nat.lt_irrefl _ h).elim⟩
        · apply (hr ri path (serial+early.2.length) early.1).imp
          intro a b h
          simpa only [Across,Visit.right,Path.site,Spine.position,projected,project,Position.deeper,
            Nat.add_lt_add_iff_right] using h
        · intro a ha b hb
          obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
          obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
          constructor
          · intro _ entered
            exact entered (key_inside right ri (serial+early.2.length) early.1 v hv).1
          · intro impossible
            change path.position v.path.site+1 < 1 at impossible
            omega
  | within _ _ _ ih => exact ih idx p serial state
  | next left separated right hl hr =>
    let early := NativeCutPatches.run left idx serial state
    apply List.pairwise_append.mpr
    refine ⟨hl idx p serial state,hr idx p (serial+early.2.length) early.1,?_⟩
    intro a ha b hb
    have aKey := key_inside left idx serial state a ha
    have bKey := key_inside right idx (serial+early.2.length) early.1 b hb
    have aPos := NativeWarmProjection.run_bounds left idx p serial state a ha
    have bPos := NativeWarmProjection.run_bounds right idx p (serial+early.2.length) early.1 b hb
    exact ⟨fun _ admitted => (separated (aPos.2 admitted)) bKey.1,
      fun _ => bPos.1 (separated aKey.2)⟩

/-- The open or closed projection of a bracketed shallow exit separates the
actual deep keys. All three entries come from the same emitted native log. -/
theorem bracketed_keys {σ : Type*} {lo : ℝ} {hi : Cut ℝ} (plan : Plan σ tree lo hi)
    (idx : Index tree) (p : Spine tree) (serial : Nat) (state : σ)
    {before middle after : Visit tree}
    (order : [before,middle,after].Sublist (NativeCutPatches.run plan idx serial state).2)
    (first : p.position middle.path.site < p.position before.path.site)
    (last : p.position middle.path.site < p.position after.path.site) :
    (projected p middle).cut.Admits before.event.key ∧ ¬ (projected p middle).cut.Admits after.event.key := by
  have three := (run_across plan idx p serial state).sublist order
  have head := (List.pairwise_cons.mp three).1 middle List.mem_cons_self
  have tail := (List.pairwise_cons.mp (List.pairwise_cons.mp three).2).1 after List.mem_cons_self
  exact ⟨head.2 first,tail.1 last⟩

private theorem boundary_le (origin width : ℝ) (positive : 0 ≤ width) {i j : Nat} (distinct : i < j) :
    origin+(i:ℝ)*width+width ≤ origin+(j:ℝ)*width := by
  have next : (i:ℝ)+1 ≤ j := by exact_mod_cast distinct
  linarith [mul_le_mul_of_nonneg_right next positive]

/-- Within one parent frame, an earlier occupied cell puts the later
left exit on its true nominal lower boundary. -/
theorem left_boundary {origin width lo price : ℝ} {hi cap : Cut ℝ} {i j : Nat}
    (positive : 0 ≤ width) (distinct : i < j)
    (earlier : (clipped origin width i lo hi cap).Contains price) :
    (clipped origin width j lo hi cap).lower = origin+(j:ℝ)*width := by
  have present := (NativeSchedule.clipped_contains ..).mp earlier
  have bound := boundary_le origin width positive distinct
  exact max_eq_left (present.2.1.1.trans (present.1.2.le.trans bound))

/-- A later occupied cell pays both clipping bounds of the earlier visit.
The earlier right exit is the ordinary open nominal boundary even if an
outer cap at that coordinate includes equality. -/
theorem right_boundary {origin width lo laterLo price : ℝ} {hi cap : Cut ℝ} {i j : Nat}
    (positive : 0 ≤ width) (distinct : i < j)
    (later : (clipped origin width j laterLo hi cap).Contains price) :
    (clipped origin width i lo hi cap).rightCut = lowerCut (origin+(i:ℝ)*width+width) := by
  have present := (NativeSchedule.clipped_contains ..).mp later
  have earlier := (boundary_le origin width positive distinct).trans present.1.1
  exact CompleteNativeGrid.clip_crosses ((NativeSchedule.meet_iff ..).mpr
    ⟨hi.downward earlier present.2.1.2,cap.downward earlier present.2.2⟩)

/-- For an actual three-callback bracket, a normalized child opening places
a named ordinary parent boundary on the child's grid. The later physical
key discharges the upper lifetime test in the alignment theorem. -/
theorem bracketed_child_grid {σ : Type*} {lo : ℝ} {hi : Cut ℝ} (plan : Plan σ tree lo hi)
    (idx : Index tree) (p : Spine tree) (serial : Nat) (state : σ) {before middle after : Visit tree}
    (order : [before,middle,after].Sublist (NativeCutPatches.run plan idx serial state).2)
    (earlier : p.position middle.path.site < p.position before.path.site)
    (later : p.position middle.path.site < p.position after.path.site)
    {z span b w parent : ℝ} (fuel j : Nat) (starting : z < b) (positive : 0 < w) (wider : 0 < parent)
    (capacity : b-(fuel:ℝ)*w ≤ z) (normalized : (∃ m : Nat, parent=(m:ℝ)*w) ∨ 2*span<parent)
    (nominal : (projected p middle).cut.endpoint = b+(j:ℝ)*parent) (live : after.event.key ≤ z+span) :
    NativeAlignment.OnGrid (NativeAlignment.origin z span b w fuel) w (projected p middle).cut.endpoint := by
  have excluded := (bracketed_keys plan idx p serial state order earlier later).2
  have boundary : (projected p middle).cut.endpoint ≤ after.event.key := by
    by_contra! below
    apply excluded
    cases tag : (projected p middle).cut.closed <;> simp [Cut.Admits,tag,below.le,not_le.mpr below]
  rw [nominal] at boundary ⊢
  exact NativeAlignment.parent_boundary z span b w parent fuel starting positive wider capacity normalized j (boundary.trans live)

end UndirectedSSSP.NativeWarmBrackets

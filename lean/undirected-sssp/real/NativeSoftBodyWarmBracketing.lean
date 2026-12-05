import NativeSoftBodyProjectedTimeline
import NativeSoftBodyTimelineReceipts

/-! A body's chronological subsequence of genuine native callbacks.
The actual warm threshold supplies a deeper retained visit on both sides
of every off-stack warm exit, even when other bodies intervene. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyWarmBracketing
open NativeVirtualTree (View)
open NativeCutPatches (Path Visit Index index)
open NativeSoftBodyRestrictedObservation (Tracks)
open NativeWarmPaths (Spine)
open NativeWarmProjection (project)
open NativeCuts (Cut)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

def locate {g : MarkTree.Tree ℝ} (v : View g) (p : Path g) : Option {q : Path v.tree // Tracks v p q} := by
  induction p with
  | leaf b c => cases v;exact some ⟨_,.leaf b c⟩
  | left cell lw rw old ih =>
    cases v with
    | left u => exact (ih u).map (fun x => ⟨x.val,.unaryLeft x.property⟩)
    | right u => exact none
    | fork a b => exact (ih a).map (fun x => ⟨_,.forkLeft x.property⟩)
  | right cell lw rw old ih =>
    cases v with
    | right u => exact (ih u).map (fun x => ⟨x.val,.unaryRight x.property⟩)
    | left u => exact none
    | fork a b => exact (ih b).map (fun x => ⟨_,.forkRight x.property⟩)

theorem kept {g : MarkTree.Tree ℝ} (v : View g) (p : Path g) (x : Site v.tree)
    (selected : v.site x=p.site) : (locate v p).isSome=true := by
  induction p with
  | leaf b c => cases v;rfl
  | left cell lw rw old ih =>
    cases v with
    | left a => exact (Option.isSome_map ..).trans (ih a x (Site.left.inj selected))
    | right a => cases selected
    | fork a b =>
      cases x with
      | left x => exact (Option.isSome_map ..).trans (ih a x (Site.left.inj selected))
      | right x => cases selected
  | right cell lw rw old ih =>
    cases v with
    | left a => cases selected
    | right b => exact (Option.isSome_map ..).trans (ih b x (Site.right.inj selected))
    | fork a b =>
      cases x with
      | right x => exact (Option.isSome_map ..).trans (ih b x (Site.right.inj selected))
      | left x => cases selected

structure Hit (v : View g) where
  native : Visit g
  localPath : Path v.tree
  tracks : Tracks v native.path localPath

def hit (v : View g) (e : Visit g) : Option (Hit v) :=
  (locate v e.path).map (fun row => ⟨e,row.val,row.property⟩)

def rows (v : View g) (xs : List (Visit g)) := xs.filterMap (hit v)

theorem contained (v : View g) (xs : List (Visit g)) : ((rows v xs).map Hit.native).Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons a xs ih =>
    unfold rows at *
    cases h : locate v a.path with
    | none => simpa only [List.filterMap_cons,hit,h,Option.map_none] using ih.cons a
    | some y => simpa only [List.filterMap_cons,hit,h,Option.map_some,List.map_cons] using ih.cons_cons a

def level {g : MarkTree.Tree ℝ} {v : View g} (spine : Spine v.tree) (x : Hit v) : Nat := spine.position x.localPath.site

structure Surrounds {g : MarkTree.Tree ℝ} {v : View g} (spine : Spine v.tree) (target : Nat) (past : List (Hit v)) (now : Hit v) (future : List (Hit v)) where
  before : Hit v
  prior : before∈past
  early : target≤level spine before
  after : Hit v
  next : after∈future
  late : target≤level spine after

theorem surrounding {g : MarkTree.Tree ℝ} {v : View g} (spine : Spine v.tree) (past : List (Hit v)) (now : Hit v) (future : List (Hit v))
    (cut : WarmDepths.Visit) (read : (WarmDepths.run ((past++now::future).map (level spine))).visits[past.length]?=some cut)
    (target : Nat) (beyond : level spine now<target) (warm : target≤cut.limit) :
    Nonempty (Surrounds spine target past now future) := by
  obtain ⟨r,at_,_,_,_,bounds⟩ := WarmDepths.visit_at (past.map (level spine)) (level spine now) (future.map (level spine))
  have agree : r=cut := Option.some.inj (at_.symm.trans (by simpa only [List.map_append,List.map_cons,List.length_map] using read))
  subst cut
  obtain ⟨left,right⟩ := (bounds target (Nat.zero_le _ |>.trans_lt beyond)).mp warm
  obtain ⟨i,hi,yes⟩ := left.resolve_left (Nat.not_le_of_lt beyond)
  obtain ⟨j,hj,also⟩ := right.resolve_left (Nat.not_le_of_lt beyond)
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
  exact ⟨⟨a,ha,yes,b,hb,also⟩⟩

theorem located {v : View g} (spine : Spine v.tree) (plan : NativeSchedule.Plan σ g lo hi) (idx : Index g) (start : Nat) (state : σ)
    (past : List (Hit v)) (now : Hit v) (future : List (Hit v))
    (selected : rows v (NativeCutPatches.run plan idx start state).2=past++now::future)
    (cut : WarmDepths.Visit) (read : (WarmDepths.run ((past++now::future).map (level spine))).visits[past.length]?=some cut)
    (target : Nat) (off : spine.position now.localPath.site<target) (warm : target≤cut.limit) :
    ∃r : Surrounds spine target past now future,
      (project spine now.localPath now.native.event.key).cut.Admits r.before.native.event.key ∧
      ¬(project spine now.localPath now.native.event.key).cut.Admits r.after.native.event.key := by
  obtain ⟨r⟩ := surrounding spine past now future cut read target off warm
  have all := contained v (NativeCutPatches.run plan idx start state).2
  rw [selected,List.map_append,List.map_cons] at all
  have older : [r.before.native].Sublist (past.map Hit.native) :=
    List.singleton_sublist.mpr (List.mem_map_of_mem (f:=Hit.native) r.prior)
  have later : [r.after.native].Sublist (future.map Hit.native) :=
    List.singleton_sublist.mpr (List.mem_map_of_mem (f:=Hit.native) r.next)
  have three := (older.append (later.cons_cons now.native)).trans all
  exact ⟨r,NativeSoftBodyProjectedTimeline.bracket v spine plan idx start state three
    r.before.tracks now.tracks r.after.tracks (off.trans_le r.early)
    (off.trans_le r.late)⟩

end UndirectedSSSP.NativeSoftBodyWarmBracketing

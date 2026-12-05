import NativeSoftBodyFrameTimeline
import NativeCappedCutFrames
import NativeCappedCallTrace

/-! The erased list of child services from one physical sweep. Each entry
contains the real state and memo before that recursive call. The pivot
itself occurs after the whole left residual and before the right one. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodySweepTimeline
open NativeColdIntervals (Range)
open NativeColdOrder (Item Acc Service hot)
open NativeColdPivot (Directory Pivot)
open NativeColdPhysical (State)
open NativeCappedFenceSweep (Inside Following area)
open NativeCappedOrderedSweep (Ready)
open NativeCappedSweep (Step)
variable {A T M : Type} {t : MarkTree.Tree ℝ}

abbrev Call (A T : Type) (t : MarkTree.Tree ℝ) (h m : Nat) (M : Type) :=
  NativeCappedCallTrace.Call A T M t h m

variable (step : Step A T t h m) (d : Directory h m) (service : Service A T t h m M)

export NativeCappedCallTrace (scan sweep)

variable (good : Fin (m+1)→M→Prop)
structure Ordered (lo hi : Nat) (xs : List (Call A T t h m M)) : Prop where
  inside : ∀x∈xs,Inside lo hi (d.bounds.get x.index) ∧ good x.index x.memo
  before : xs.Pairwise (fun a b => Following (d.bounds.get a.index) (d.bounds.get b.index))

private theorem nil (lo hi : Nat) : Ordered (A:=A) (T:=T) (t:=t) d good lo hi [] := ⟨by simp,.nil⟩

private theorem one (x : Call A T t h m M) (valid : good x.index x.memo) :
    Ordered d good (d.bounds.get x.index).first.val ((d.bounds.get x.index).last.val+1) [x] :=
  ⟨by intro y hit;obtain rfl := List.mem_singleton.mp hit;exact ⟨⟨le_rfl,Nat.lt_succ_self _⟩,valid⟩,by simp⟩

private theorem join {a b c : Nat} (ab : a≤b) (bc : b≤c) {xs ys : List (Call A T t h m M)}
    (left : Ordered d good a b xs) (right : Ordered d good b c ys) : Ordered d good a c (xs++ys) := by
  constructor
  · intro x h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨⟨first,last⟩,fresh⟩ := left.inside x h
      exact ⟨⟨first,last.trans_le bc⟩,fresh⟩
    · obtain ⟨⟨first,last⟩,fresh⟩ := right.inside x h
      exact ⟨⟨ab.trans first,last⟩,fresh⟩
  · exact List.pairwise_append.mpr ⟨left.before,right.before,fun i ix j jy => ((left.inside _ ix).1.2).trans_le ((right.inside _ jy).1.1)⟩

variable (positioned : NativeCappedSweep.Positioned step d)
variable (fresh : ∀p : Pivot A h m,good p.index (service.first p))
include positioned fresh

theorem scanned (fuel : Nat) (r : Range h) (a : Acc A T t h m M) :
    Ordered d good r.first.val (r.last.val+1) (scan step d service fuel r a) := by
  induction fuel generalizing r a with
  | zero => exact nil ..
  | succ fuel ih =>
    let out := step r a.opened a.state
    cases chosen : out.pivot with
    | none => simp only [scan,show (step r a.opened a.state).pivot=none from chosen];exact nil ..
    | some p =>
      let rect := d.bounds.get p.index
      let launch := {a with state:=out.physical,opened:=out.opened,probes:=a.probes+1,starts:=a.starts+1}
      let left := if before : r.first.val<rect.first.val then
        NativeCappedSweep.scan step d service fuel (NativeColdIntervals.left r rect before) launch else launch
      let first := if before : r.first.val<rect.first.val then scan step d service fuel (NativeColdIntervals.left r rect before) launch else []
      let here : Call A T t h m M := ⟨p.index,service.first p,left.state⟩
      let after := hot service p.index (service.first p) left
      let last := if next : rect.last.val<r.last.val then scan step d service fuel (NativeColdIntervals.right r rect next) after else []
      have inner := positioned r a.opened a.state p chosen
      have early : Ordered d good r.first.val rect.first.val first := by
        dsimp only [first];split
        · rename_i positive
          have edge : (NativeColdIntervals.left r rect positive).last.val+1=rect.first.val := by
            change rect.first.val-1+1=_;omega
          exact edge ▸ ih (NativeColdIntervals.left r rect positive) launch
        · exact nil ..
      have late : Ordered d good (rect.last.val+1) (r.last.val+1) last := by
        dsimp only [last];split
        · rename_i past
          exact ih (NativeColdIntervals.right r rect past) after
        · exact nil ..
      have middle := join d good inner.1 (rect.ordered.trans (Nat.le_succ _)) early (one d good here (fresh p))
      have all := join d good (inner.1.trans (rect.ordered.trans (Nat.le_succ _))) (Nat.add_le_add_right inner.2 1) middle late
      simp only [scan,show (step r a.opened a.state).pivot=some p from chosen]
      exact (List.append_assoc first [here] last) ▸ all

theorem swept (xs : List (Item M h m)) (lo hi : Nat) (a : Acc A T t h m M)
    (valid : Ready d good lo hi xs) : Ordered d good lo hi (sweep step d service xs a) := by
  induction xs generalizing lo a with
  | nil => exact nil ..
  | cons p ps ih =>
    let rect := area d p
    let next := match p with
      | .cold r => NativeCappedSweep.scan step d service (NativeColdOrder.length r) r a
      | .hot i v => hot service i v a
    let first := match p with
      | .cold r => scan step d service (NativeColdOrder.length r) r a
      | .hot i v => [⟨i,v,a.state⟩]
    have start : Ordered d good rect.first.val (rect.last.val+1) first := by
      cases p with
      | cold r => exact scanned step d service good positioned fresh _ _ _
      | hot i v => exact one d good (⟨i,v,a.state⟩ : Call A T t h m M) (valid.valid _ List.mem_cons_self).2
    have here := (valid.valid _ List.mem_cons_self).1
    have widened := join d good here.1 (rect.ordered.trans (Nat.le_succ _))
      (nil (A:=A) (T:=T) (t:=t) d good lo rect.first.val) start
    have tail : Ready d good (rect.last.val+1) hi ps := by
      refine ⟨(List.pairwise_cons.mp valid.sorted).2,?_⟩
      intro x member
      have rest := valid.valid x (List.mem_cons_of_mem _ member)
      exact ⟨⟨(List.pairwise_cons.mp valid.sorted).1 x member,rest.1.2⟩,rest.2⟩
    have all := join d good (here.1.trans (rect.ordered.trans (Nat.le_succ _))) here.2 widened (ih _ next tail)
    cases p <;> exact all

omit positioned fresh

open NativeClockMachine (Frame)
open NativeSoftBodyFrameTimeline (Patch atRoute)
open NativeColdOffers (Handles)
open NativeColdProgram (Group Program Loop)
open NativeClockGaps (Anchors)
open OriginalOutput (Graph)
open NativeCutPatches (Visit index)
open NativeSchedule (Plan lowerCut)
open MarkTree (Site)
open scoped NNReal
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
variable {A V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V} [DecidableEq A]

/-- The actual calls of this physical frame, using its genuine force
step, saved hot list and transient state after each earlier child. -/
def selections (slots : Handles A h) (leaders : Array (NativeSplitBlocks.Index h))
    (gr : Group G pts h (Program G pts h k) t) (f : Frame gr.width)
    (service : Service A T full h gr.count M) (s : Loop A T full h gr.count M) :=
  sweep (NativeColdForce.step slots leaders gr.gaps gr.directory f) gr.directory service s.items
    ⟨s.physical,s.opened,[],0,0,0,0⟩

theorem selection_order (slots : Handles A h) (leaders : Array (NativeSplitBlocks.Index h))
    (gr : Group G pts h (Program G pts h k) t) (f : Frame gr.width)
    (service : Service A T full h gr.count M) (s : Loop A T full h gr.count M)
    (good : Fin (gr.count+1)→M→Prop) (fresh : ∀p,good p.index (service.first p))
    (ready : Ready gr.directory good gr.range.first.val (gr.range.last.val+1) s.items) :
    Ordered gr.directory good gr.range.first.val (gr.range.last.val+1) (selections slots leaders gr f service s) :=
  swept _ gr.directory service good (NativeColdForce.position slots leaders gr.gaps gr.directory f) fresh _ _ _ _ ready

/-- Turn all genuine selected child streams of a single invocation into
one typed frame. The children are combined in exactly their physical
call order. The result also covers an entirely cold, unsuccessful scan. -/
theorem frame (slots : Handles A h) (leaders : Array (NativeSplitBlocks.Index h))
    (gr : Group G pts h (Program G pts h k) t) (name : Site t→Option A)
    (roster : NativeCappedShape.Roster slots leaders gr name) (layout : NativeCappedTemporalLayout.GroupData slots gr name)
    (f : Frame gr.width) (fits : (lowerCut f.slice.lower).Included f.slice.rightCut)
    (service : Service A T full h gr.count M) (s : Loop A T full h gr.count M)
    (good : Fin (gr.count+1)→M→Prop) (fresh : ∀p,good p.index (service.first p))
    (ready : Ready gr.directory good gr.range.first.val (gr.range.last.val+1) s.items)
    (child : ∀(x : Call A T full h gr.count M),good x.index x.memo→Plan Unit (gr.target x.index) f.slice.lower f.slice.rightCut) :
    let rows := selections slots leaders gr f service s
    let ordered := selection_order slots leaders gr f service s good fresh ready
    let pieces := rows.attach.map fun x => atRoute (gr.route x.val.index) (.payload (child x.val (ordered.inside x.val x.property).2))
    ∃plan : Plan Unit t f.slice.lower f.slice.rightCut,
      ∀serial,(NativeCutPatches.run plan (index t) serial ()).2=NativeSoftBodyFrameTimeline.calls pieces serial := by
  intro rows ordered pieces
  apply NativeSoftBodyFrameTimeline.emitted pieces _ fits
  apply List.pairwise_map.mpr
  have inOrder : (rows.attach.map Subtype.val).Pairwise (fun a b => Following (gr.directory.bounds.get a.index) (gr.directory.bounds.get b.index)) := (List.attach_map_subtype_val rows).symm ▸ ordered.before
  apply (List.pairwise_map.mp inOrder).imp
  intro x y apart
  exact NativeSoftBodyFrameTimeline.physical_order slots gr name layout _ _
    (NativeCappedCutFrames.ordinal slots leaders gr name roster _ _ apart) f _ _

end UndirectedSSSP.NativeSoftBodySweepTimeline

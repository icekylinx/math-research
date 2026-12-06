import NativeSoftBodyWarmBracketing

/-! A bracket forces the observed shallow face to be an ordinary grid
boundary. On a left exit the previous deeper key is already above the
first usable floor. On a right exit the later deeper key is within the
permanent cap and fails the current right cut. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyWarmGeometry
open NativeWarmPaths (Spine)
open NativeWarmProjection (project)
open NativeSoftBodyWarmBracketing (Hit Surrounds level rows)
open NativeVirtualTree (View)
open NativeCutPatches (Path Visit Index)
open NativeCuts (Cut)
open NativeSchedule (lowerCut meet)
open NativeAlignment (OnGrid)
open NativeWarmResidency (Entry)
open NativeSavedStack (Shape)
open NativeWarmStackPositions (Frame focus)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

/-- Find the actual hanging exit of a noncentral selected path. -/
theorem self (p : Spine g) (path : Path g) (key : ℝ) (x : Site g)
    (off : p.position path.site<p.position x) :
    ∃f,focus p path.site path=some f ∧ f.matched=true ∧
      (project p path key).cut=(if f.left then lowerCut f.cell.lower else f.cell.rightCut) := by
  induction p with
  | leaf => cases x;cases path;exact (Nat.lt_irrefl _ off).elim
  | left p ih =>
    cases path with
    | left cell lw rw path =>
      cases x with
      | right x => change _+1<1 at off;omega
      | left x => exact ih path x (Nat.lt_of_succ_lt_succ off)
    | right cell lw rw path => exact ⟨⟨cell,false,true⟩,rfl,rfl,rfl⟩
  | right p ih =>
    cases path with
    | left cell lw rw path => exact ⟨⟨cell,true,true⟩,rfl,rfl,rfl⟩
    | right cell lw rw path =>
      cases x with
      | left x => change _+1<1 at off;omega
      | right x => exact ih path x (Nat.lt_of_succ_lt_succ off)

private theorem meet_open (a cap : ℝ) (reaches : a≤cap) :
    meet (lowerCut a) ⟨cap,true⟩=lowerCut a := by
  rcases eq_or_lt_of_le reaches with rfl|lt
  · simp [meet,lowerCut]
  · simp [meet,lowerCut,lt]

theorem ordinary (e : Entry) (origin : ℝ) (f : Frame) (actual : Shape e origin f)
    (c : Cut ℝ) (inside : c=if f.left then lowerCut f.cell.lower else f.cell.rightCut)
    (old next : ℝ) (past : c.Admits old) (future : ¬c.Admits next)
    (started : e.first≤old) (alive : next≤e.cap) :
    c=lowerCut c.endpoint ∧ OnGrid origin e.width c.endpoint := by
  cases side : f.left with
  | true =>
    have face : c=lowerCut f.cell.lower := by simpa only [side,ite_true] using inside
    rw [face] at past ⊢
    have prior : old<f.cell.lower := lt_of_not_ge past
    have stored : f.cell.lower=max f.cell.nominal e.first := actual.lower
    have raw : f.cell.lower=f.cell.nominal := by
      rw [stored] at prior ⊢
      exact max_eq_left (le_of_not_gt (fun h => (not_lt_of_ge started) (prior.trans_eq (max_eq_right h.le))))
    exact ⟨rfl,raw.symm ▸ actual.on⟩
  | false =>
    have face : c=f.cell.rightCut := by simpa only [side,Bool.false_eq_true,ite_false] using inside
    have stored : f.cell.rightCut=meet (lowerCut (f.cell.nominal+e.width)) ⟨e.cap,true⟩ := actual.upper
    have beyond : f.cell.nominal+e.width≤next := by
      by_contra! early
      apply future
      rw [face,stored,NativeSchedule.meet_iff]
      exact ⟨not_le.mpr early,alive⟩
    have boundary := face.trans (stored.trans (meet_open _ _ (beyond.trans alive)))
    rw [boundary]
    exact ⟨rfl,NativeCappedClockRegular.successor actual.on⟩

/-- Select both witnesses from the actual warm cursor before deriving the
ordinary face on the shallow exit. The caller supplies only the resident
clock fields at selected, inhabited native frames. -/
theorem bracket {g : MarkTree.Tree ℝ} (v : View g) (spine : Spine v.tree)
    (plan : NativeSchedule.Plan σ g lo hi) (idx : Index g) (start : Nat) (state : σ)
    (past : List (Hit v)) (now : Hit v) (future : List (Hit v))
    (selected : rows v (NativeCutPatches.run plan idx start state).2=past++now::future)
    (cursor : WarmDepths.Visit) (at_ : (WarmDepths.run ((past++now::future).map (level spine))).visits[past.length]?=some cursor)
    (target : Site v.tree) (off : spine.position now.localPath.site<spine.position target)
    (warm : spine.position target≤cursor.limit) (e : Entry) (origin : ℝ)
    (record : ∀f,focus spine now.localPath.site now.localPath=some f→Shape e origin f)
    (first : ∀a∈past,spine.position target≤level spine a→e.first≤a.native.event.key)
    (cap : ∀b∈future,spine.position target≤level spine b→b.native.event.key≤e.cap) :
    let c := (project spine now.localPath now.native.event.key).cut
    ∃r : Surrounds spine (spine.position target) past now future,
      c=lowerCut c.endpoint ∧ OnGrid origin e.width c.endpoint ∧
      r.before.native.event.key<c.endpoint ∧ c.endpoint≤r.after.native.event.key := by
  intro c
  obtain ⟨r,prior,next⟩ := NativeSoftBodyWarmBracketing.located spine plan idx start state past now future selected cursor at_
    (spine.position target) off warm
  obtain ⟨f,on,_,side⟩ := self spine now.localPath now.native.event.key target off
  obtain ⟨eq,grid⟩ := ordinary e origin f (record f on) c side _ _ prior next
    (first _ r.prior r.early) (cap _ r.next r.late)
  change c.Admits _ at prior
  change ¬c.Admits _ at next
  conv at prior => lhs;rw [eq]
  conv at next => arg 1;lhs;rw [eq]
  exact ⟨r,eq,grid,lt_of_not_ge prior,le_of_not_gt (fun early => next (not_le.mpr early))⟩

end UndirectedSSSP.NativeSoftBodyWarmGeometry

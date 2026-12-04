import NativeOtherGroups

/-! A previously corrected warm minimum has an exact position at a bracketed
shallower exit. Both the absence of false winners and the absence of hidden
eligible tickets respect the two depth tie orders at an ordinary boundary. -/

noncomputable section
namespace UndirectedSSSP.NativeSavedBoundary

open NativeCuts (Cut)
open NativeSchedule (lowerCut meet)
open NativeWarmResidency (Entry)
open NativeWarmProjection (Region Position projected region)
open NativeWarmKeys (exactKey)
open NativeWarmPaths (Spine)
open NativeAlignment (OnGrid)
open NativeWarmCorrection (locate)
open NativeCutPatches (Visit)
open MarkTree (Site)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

private theorem sides (p : Spine g) (observer later : Site g) (deep : p.position observer < p.position later) :
    region p observer=.left (p.position observer) ∨ region p observer=.right (p.position observer) := by
  induction p with
  | leaf => cases observer; cases later; exact (Nat.lt_irrefl _ deep).elim
  | left p ih =>
    cases observer with
    | right => exact .inr rfl
    | left y =>
      cases later with
      | right _ => simp [Spine.position] at deep
      | left x =>
        rcases ih y x (Nat.lt_of_succ_lt_succ deep) with early|late
        · exact .inl (congrArg Region.deeper early)
        · exact .inr (congrArg Region.deeper late)
  | right p ih =>
    cases observer with
    | left => exact .inl rfl
    | right y =>
      cases later with
      | left _ => simp [Spine.position] at deep
      | right x =>
        rcases ih y x (Nat.lt_of_succ_lt_succ deep) with early|late
        · exact .inl (congrArg Region.deeper early)
        · exact .inr (congrArg Region.deeper late)

private theorem range (e : Entry) (good : e.Sound) {base : ℝ} {cut : Cut ℝ}
    (saved : e.status=.saved base cut) :
    e.minimum≤e.cap ∧
      (let l := locate base e.width e.minimum
       l≤e.minimum ∧ e.minimum<l+e.width ∧ (l=base ∨ l=base+e.width ∨ l=base+e.width+e.width)) := by
  have facts := good.2
  rw [saved] at facts
  obtain ⟨cap,inside,failed,high⟩ := facts
  have low : base≤e.minimum := le_of_not_gt (fun h => failed (inside (v:=e.minimum) (not_le.mpr h)))
  exact ⟨cap,NativeWarmCorrection.locate_correct good.1 low high⟩

private theorem right_contains (e : Entry) {l : ℝ} (near : e.minimum≤e.cap) (below : e.minimum<l+e.width) :
    (meet (lowerCut (l+e.width)) ⟨e.cap,true⟩).Admits e.minimum :=
  (NativeSchedule.meet_iff ..).mpr ⟨not_le.mpr below,near⟩

/-- For a right hanging group a corrected winner always passes its true-LCA
dispatch below the observer, even before using the ordinary-grid invariant. -/
theorem right_winner (e : Entry) (good : e.Sound) {base : ℝ} {cut : Cut ℝ} (saved : e.status=.saved base cut)
    (right : e.left=false) (p : Spine g) (v : Visit g) (x : Site g)
    (deep : p.position v.path.site < p.position x) (wins : e.key≤exactKey (projected p v)) :
    (v.reading.cut x).Admits e.minimum := by
  obtain ⟨near,_,below,_⟩ := range e good saved
  have compare := wins
  simp only [Entry.key,saved,NativeWarmKeys.corrected,not_lt.mpr near,right,Bool.false_eq_true,↓reduceIte] at compare
  have admits := ((NativeWarmKeys.exact_le ..).mp compare).1 (right_contains e near below)
  rwa [NativeWarmCorrection.cold_cut p v x deep] at admits

/-- At an ordinary shallower boundary on this exit's persistent grid, the
saved heap key wins exactly when the common true cut admits the minimum.
The first usable bound is already behind this bracketed observer. -/
theorem exact (e : Entry) (good : e.Sound) {base : ℝ} {cut : Cut ℝ} (saved : e.status=.saved base cut)
    (p : Spine g) (v : Visit g) (x : Site g) (deep : p.position v.path.site < p.position x)
    (depth : e.depth=p.position x) (origin t : ℝ) (atCut : (projected p v).cut=lowerCut t)
    (on : OnGrid origin e.width t) (baseOn : OnGrid origin e.width base) (opened : e.first<t) :
    e.key≤exactKey (projected p v) ↔ (v.reading.cut x).Admits e.minimum := by
  let obs := projected p v
  let l := locate base e.width e.minimum
  obtain ⟨near,lo,hi,cells⟩ := range e good saved
  change l≤e.minimum at lo
  change e.minimum<l+e.width at hi
  have locus : OnGrid origin e.width l := NativeWarmKeys.located_grid baseOn cells
  obtain ⟨i,index⟩ := locus
  have split := NativeWarmKeys.no_interior good.1 i on
  rw [←index] at split
  have current : v.reading.cut x=lowerCut t := (NativeWarmCorrection.cold_cut p v x deep).symm.trans atCut
  rw [current]
  change e.key≤exactKey obs ↔ ¬t≤e.minimum
  have atObs : obs.cut=lowerCut t := atCut
  have regions : obs.region=.left (p.position v.path.site) ∨ obs.region=.right (p.position v.path.site) := by
    rw [show obs.region=region p v.path.site from NativeWarmProjection.project_region ..]
    exact sides p v.path.site x deep
  have leftTie : ¬(Region.left e.depth).TieLE obs.region := by
    rcases regions with tag|tag <;> simp [tag,Region.TieLE,depth,not_le_of_gt deep]
  have rightTie : (Region.right e.depth).TieLE obs.region := by
    rcases regions with tag|tag <;> simp [tag,Region.TieLE,depth,deep.le]
  cases which : e.left with
  | false =>
    constructor
    · intro selected
      have ready := right_winner e good saved which p v x deep selected
      simpa [current,lowerCut,Cut.Admits] using ready
    · intro due
      have high := split.resolve_left (fun low => due (low.trans lo))
      simp only [Entry.key,saved,NativeWarmKeys.corrected,not_lt.mpr near,which,Bool.false_eq_true,↓reduceIte]
      apply (NativeWarmKeys.exact_le ..).mpr
      refine ⟨?_,fun _ => rightTie⟩
      rw [atObs]
      intro z under
      exact NativeSchedule.open_le high ((NativeSchedule.meet_iff ..).mp under).1
  | true =>
    simp only [Entry.key,saved,NativeWarmKeys.corrected,not_lt.mpr near,which,↓reduceIte]
    rw [NativeWarmKeys.exact_le]
    change NativeWarmProjection.Ordered ⟨lowerCut (max l e.first),.left e.depth⟩ obs ↔ ¬t≤e.minimum
    constructor
    · rintro ⟨included,tie⟩ past
      have low : t≤l := split.resolve_right (fun upper => (not_lt_of_ge past) (hi.trans_le upper))
      have equality : max l e.first=t := by
        have bound := ProxyCalendar.endpoint_mono included
        rw [atObs] at bound
        exact le_antisymm bound (low.trans (le_max_left ..))
      exact leftTie (tie (by rw [atObs,equality]))
    · intro due
      have strict : max l e.first<t := max_lt (lo.trans_lt (lt_of_not_ge due)) opened
      refine ⟨?_,?_⟩
      · rw [atObs]; exact NativeSchedule.open_le strict.le
      · intro eq
        have same := congrArg Cut.endpoint (eq.trans atObs)
        exact (ne_of_lt strict same).elim

/-- The bracket in the native layout supplies both the open tag and the
multilevel alignment. Only the earlier initialization of this saved proxy
and the actual child opening chain are carried between observations. -/
theorem bracket (e : Entry) (good : e.Sound) {base : ℝ} {cut : Cut ℝ} (saved : e.status=.saved base cut)
    {σ : Type*} {l r : MarkTree.Tree ℝ} (width : ℝ) (positive : 0<width)
    (window : σ → Option NativeSchedule.Window) (left : NativeSchedule.Layout σ l) (right : NativeSchedule.Layout σ r)
    (idx : NativeCutPatches.Index (.join l width r)) (p : Spine (.join l width r))
    (lo : ℝ) (hi : Cut ℝ) (bounds : (lowerCut lo).Included hi) (serial : Nat) (business : σ)
    (frame : NativeSchedule.Window) (opened : window business=some frame) {a b c : Visit (.join l width r)}
    (fired : [a,b,c].Sublist (NativeCutPatches.run
      (NativeSchedule.compile (.node width positive window left right) lo hi bounds) idx serial business).2)
    (past : 1<p.position a.path.site) (here : p.position b.path.site=1) (future : 1<p.position c.path.site)
    (x : Site (.join l width r)) (deeper : 1<p.position x) (depth : e.depth=p.position x)
    {last : NativeWarmFrames.Grid} (chain : NativeWarmFrames.Chain ⟨frame.origin,width,positive⟩ last)
    (life : chain.spans a.event.key c.event.key) (step : e.width=last.width)
    (baseOn : OnGrid last.origin e.width base) (started : e.first≤a.event.key) :
    e.key≤exactKey (projected p b) ↔ (b.reading.cut x).Admits e.minimum := by
  obtain ⟨i,boundary⟩ := NativeWarmGrid.bracketed_boundary width positive window left right idx p lo hi bounds serial
    business frame opened fired past here future
  have aligned := NativeWarmFrames.bracketed_chain width positive window left right idx p lo hi bounds serial
    business frame opened fired past here future chain life
  rw [boundary,←step] at aligned
  have before := (NativeWarmBrackets.bracketed_keys
    (NativeSchedule.compile (.node width positive window left right) lo hi bounds) idx p serial business fired
    (here ▸ past) (here ▸ future)).1
  rw [boundary] at before
  exact exact e good saved p b x (here ▸ deeper) depth last.origin _ boundary aligned baseOn
    (started.trans_lt (lt_of_not_ge before))

end UndirectedSSSP.NativeSavedBoundary

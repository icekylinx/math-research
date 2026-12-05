import NativeSoftBodyPriorityUpdates
import NativeSoftBodyObservedPath
import NativeSavedStack

/-! Warm-owner descriptor reads on the numerical frames actually written by
the retained capped traversal. Both local and off-stack groups reuse this
single snapshot, including for subsequent minima of the same donor. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyWarmDispatch
open NativeCuts (Cut)
open NativeCutPatches (Path Visit Index)
open NativeWarmPaths (Spine)
open NativeWarmProjection (Position projected)
open NativeCutTable (Face paint extent)
open NativeClockLCA (size offset)
open NativeFrameRun (Frames Located Snapshot)
open NativeGroupLookup (Window Box)
open NativeWarmHook (Descriptor Decision)
open NativeGroupCuts (Group hanging)
open NativeWarmResidency (Entry)
open NativeWarmCharges (Good Store)
open NativeSoftBodyActiveFrames (Source)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
local instance (c : Cut ℝ) (z : ℝ) : Decidable (c.Admits z) := by unfold Cut.Admits;split <;> infer_instance

private theorem painted {g : MarkTree.Tree ℝ} (p : Path g) (base : Nat) (data : Array Face)
    (room : base+size g≤data.size) : Frames p base (paint p base data) := by
  induction p generalizing base data with
  | leaf => trivial
  | @left l r cell lw rw child ih =>
    have center : base+extent lw+1<data.size := by rw [NativeCutTable.extent_exact];simp only [size] at room;omega
    have ends : base+1+size l≤base+extent lw+1 := by rw [NativeCutTable.extent_exact];omega
    refine ⟨?_,ih _ _ ?_⟩
    · unfold paint
      rw [NativeCutTable.outside child _ _ _ (.inr ends)]
      exact Array.getElem?_setIfInBounds_self_of_lt center
    · simp only [NativeCutTable.enter,Array.size_setIfInBounds];omega
  | @right l r cell lw rw child ih =>
    have center : base+extent lw+1<data.size := by rw [NativeCutTable.extent_exact];simp only [size] at room;omega
    refine ⟨?_,ih _ _ ?_⟩
    · unfold paint
      rw [NativeCutTable.outside child _ _ _ (.inl (by omega))]
      exact Array.getElem?_setIfInBounds_self_of_lt center
    · simp only [NativeCutTable.enter,Array.size_setIfInBounds,NativeCutTable.extent_exact];simp only [size] at room;omega

def sample (p : NativeSoftBodyActiveFrames.Position g (.vertex b)) (cut : Cut ℝ) (f : ProxyCalendar.Fire) : Snapshot :=
  let s := NativeSoftBodyActiveFrames.observe p cut
  ⟨f,s.address,s.frames⟩

theorem actual (p : NativeSoftBodyActiveFrames.Position g (.vertex b)) (cut : Cut ℝ) (f : ProxyCalendar.Fire) :
    Located 0 p.prior (sample p cut f) ⟨f,NativeCappedPatchedPaths.leaf p.toPosition cut⟩ := by
  let path := NativeCappedPatchedPaths.leaf p.toPosition cut
  have page : (sample p cut f).data=paint path 0 p.prior := p.aligned (.leaf b cut)
  have addr : (sample p cut f).address=offset path.site :=
    (Nat.add_zero p.base).symm.trans (p.atSite (.leaf b cut))
  refine ⟨rfl,by simpa only [Nat.zero_add] using addr,?_,?_,?_⟩
  · exact ⟨page ▸ NativeCutTable.paint_size _ _ _,fun i out => page ▸ NativeCutTable.outside path _ _ i out⟩
  · intro y
    rw [page]
    exact NativeCutTable.paint_read path y 0 _ ((Nat.zero_add _).symm ▸ p.room)
  · rw [page]
    exact painted path _ _ ((Nat.zero_add _).symm ▸ p.room)

def lookup (source : NativeSoftBodyEulerQueries.Index) (s : Snapshot) (d : Descriptor) : Option Window :=
  match d.box.peek s.address s.data with
  | some localWindow => some localWindow
  | none =>
    let owner := (NativeSoftBodyEulerQueries.query source s.address d.sample).ownerSlot
    (NativeCutTable.read s.data owner s.address d.sample).map fun c => ⟨c.endpoint,c⟩

theorem lookup_spec (src : Source g) (idx : Index g) (group : Group g) (x : Site g)
    (rep : NativeGroupLookup.represents group x) {v : Visit g} {prior : Array Face} {s : Snapshot} (active : Located 0 prior s v) :
    lookup src.index s ⟨NativeGroupLookup.box group idx 0,offset x⟩=
      some ⟨(NativeGroupLookup.localFrame group v.path).elim (group.dispatch v.path).endpoint Window.nominal,group.dispatch v.path⟩ := by
  have old := NativeGroupLookup.lookup_exact idx group x rep active
  unfold NativeGroupLookup.lookup at old
  unfold lookup
  split <;> rename_i seen
  · simpa only [seen] using old
  · simp only [seen] at old
    rw [src.exact,active.address,Nat.zero_add,NativeSoftBodyEulerQueries.query_exact]
    simp only [NativeSoftBodyEulerWords.name,Nat.zero_add,NativeSoftBodyFrameRead.indexed]
    simpa only [NativeCutTable.query,active.address,Nat.zero_add,NativeFrameIndex.query_slot] using old

def test (source : NativeSoftBodyEulerQueries.Index) (snap : Snapshot) (obs : Position) (s : Store n)
    (dir : Vector Descriptor n) : Decision n :=
  match NativeWarmMaster.poll s.master obs with
  | none => .stop
  | some x =>
    match s.slots.get x with
    | none => .stop
    | some e =>
      match lookup source snap (dir.get x) with
      | none => .stop
      | some win =>
        if win.cut.Admits e.minimum then .release x win.cut else .update ⟨x,.reject win.nominal win.cut⟩

theorem test_exact (src : Source g) (idx : Index g) (spine : Spine g) {v : Visit g} {prior : Array Face} {snap : Snapshot}
    (active : Located 0 prior snap v) (s : Store n) (dir : Vector Descriptor n)
    (registered : ∀i e,s.slots.get i=some e→NativeWarmHook.Describes spine idx (dir.get i) e) :
    test src.index snap (projected spine v) s dir=NativeWarmHook.test (NativeClockLCA.prepare g) snap (projected spine v) s dir := by
  cases polled : NativeWarmMaster.poll s.master (projected spine v) with
  | none => simp only [test,NativeWarmHook.test,polled]
  | some i =>
    cases hit : s.slots.get i with
    | none => simp only [test,NativeWarmHook.test,polled,hit]
    | some e =>
      simp only [test,NativeWarmHook.test,polled,hit]
      obtain ⟨x,a,grp,box,sample,_,_⟩ := registered i e hit
      have row : dir.get i=⟨NativeGroupLookup.box a idx 0,offset x⟩ := by
        have h : ∀ d : Descriptor,d.box=NativeGroupLookup.box a idx 0→d.sample=offset x→d=⟨NativeGroupLookup.box a idx 0,offset x⟩ := by rintro ⟨_,_⟩ rfl rfl;rfl
        exact h _ box sample
      have rep := NativeGroupLookup.hanging_represents spine x a grp
      rw [row,lookup_spec src idx a x rep active,NativeGroupLookup.lookup_exact idx a x rep active]

/-- Grid records used by a still-resident saved proxy. The alternatives
record the actual current frame or its aligned off-stack boundary. -/
inductive SavedAt {g : MarkTree.Tree ℝ} (spine : Spine g) (v : Visit g) (x : Site g) (e : Entry) (base : ℝ) : Prop where
  | frame (f : NativeWarmStackPositions.Frame) (seen : NativeWarmStackPositions.focus spine x v.path=some f)
      (origin : ℝ) (shape : NativeSavedStack.Shape e origin f)
      (grid : NativeAlignment.OnGrid origin e.width base) (usable : e.first≤e.minimum)
  | deeper (deep : spine.position v.path.site<spine.position x) (origin t : ℝ)
      (cut : (projected spine v).cut=NativeSchedule.lowerCut t) (grid : NativeAlignment.OnGrid origin e.width t)
      (saved : NativeAlignment.OnGrid origin e.width base) (opened : e.first<t)

structure RegionAt {g : MarkTree.Tree ℝ} (spine : Spine g) (idx : Index g) (v : Visit g) (d : Descriptor) (e : Entry) where
  site : Site g
  group : Group g
  registered : hanging spine site=some group
  box : d.box=NativeGroupLookup.box group idx 0
  sample : d.sample=offset site
  side : e.left=NativeWarmHook.side group
  width : e.width=NativeWarmHook.pitch group
  depth : e.depth=spine.position site
  ceiling : e.status=.beyond → (group.dispatch v.path).endpoint≤e.cap
  earlier : ∀c,e.status=.admitted c → c.Included (group.dispatch v.path)
  grid : ∀base c,e.status=.saved base c → SavedAt spine v site e base

private theorem saved_exact {g : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ} (plan : NativeSchedule.Plan σ g lo hi)
    (idx : Index g) (spine : Spine g) (serial : Nat) (business : σ) {v : Visit g}
    (fired : v∈(NativeCutPatches.run plan idx serial business).2) {d : Descriptor} {e : Entry}
    (r : RegionAt spine idx v d e) (sound : e.Sound) {base : ℝ} {cut : Cut ℝ} (saved : e.status=.saved base cut) :
    e.key≤NativeWarmKeys.exactKey (projected spine v) ↔ (r.group.dispatch v.path).Admits e.minimum := by
  cases r.grid base cut saved with
  | frame f seen origin shape on usable =>
    exact NativeSavedStack.observed e sound saved plan idx spine serial business fired r.site r.group r.registered
      seen r.depth r.side origin shape on usable
  | deeper deep origin t atCut on baseOn opened =>
    have raw := NativeSavedBoundary.exact e sound saved spine v r.site deep r.depth origin t atCut on baseOn opened
    rw [NativeGroupCuts.deeper_dispatch spine v.path r.site r.group r.registered deep]
    exact raw

private theorem tentative_visible {g : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ} (plan : NativeSchedule.Plan σ g lo hi)
    (idx : Index g) (spine : Spine g) (serial : Nat) (business : σ) {v : Visit g}
    (fired : v∈(NativeCutPatches.run plan idx serial business).2) {d : Descriptor} {e : Entry}
    (r : RegionAt spine idx v d e) (positive : 0<e.width) (admit : (r.group.dispatch v.path).Admits e.minimum) :
    NativeWarmKeys.tentativeKey (NativeWarmCorrection.tentative e.left e.width e.minimum)≤NativeWarmKeys.exactKey (projected spine v) := by
  cases atExit : NativeGroupLookup.localFrame r.group v.path with
  | some win =>
    obtain ⟨record,seen,_,cut,side,width⟩ := NativeWarmHook.stack_frame spine v.path r.site r.group r.registered win atExit
    rw [NativeGroupLookup.local_correct r.group v.path atExit] at cut
    rw [r.side,←side,r.width,←width]
    exact NativeWarmKeys.on_stack_visible (NativeWarmCorrection.stack_located plan idx spine serial business v fired record seen) (cut.symm ▸ admit)
  | none =>
    have deep := NativeWarmHook.absent_deeper spine v.path r.site r.group r.registered atExit
    have cut := NativeGroupCuts.deeper_dispatch spine v.path r.site r.group r.registered deep
    have face := NativeWarmCorrection.cold_cut spine v r.site deep
    rw [cut] at admit
    have up : e.minimum≤(projected spine v).cut.endpoint := face.symm ▸ NativeSchedule.accepted_le admit
    apply (NativeWarmKeys.tentative_le ..).mpr
    cases h : e.left <;> simp only [NativeWarmCorrection.tentative,Bool.false_eq_true,ite_false,ite_true] <;> linarith

theorem visible {g : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ} (plan : NativeSchedule.Plan σ g lo hi)
    (idx : Index g) (spine : Spine g) (serial : Nat) (business : σ) {v : Visit g}
    (fired : v∈(NativeCutPatches.run plan idx serial business).2) {d : Descriptor} {e : Entry}
    (r : RegionAt spine idx v d e) (sound : e.Sound) (admit : (r.group.dispatch v.path).Admits e.minimum) :
    e.key≤NativeWarmKeys.exactKey (projected spine v) := by
  cases kind : e.status with
  | tentative | finite | admitted =>
    simpa only [Entry.key,kind] using tentative_visible plan idx spine serial business fired r sound.1 admit
  | beyond =>
    have far : e.cap<e.minimum := by simpa only [kind] using sound.2
    exact (not_le_of_gt far ((NativeSchedule.accepted_le admit).trans (r.ceiling kind))).elim
  | saved base c => exact (saved_exact plan idx spine serial business fired r sound kind).mpr admit

theorem corrected {g : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ} (plan : NativeSchedule.Plan σ g lo hi)
    (idx : Index g) (spine : Spine g) (serial : Nat) (business : σ) {v : Visit g}
    (fired : v∈(NativeCutPatches.run plan idx serial business).2) {d : Descriptor} {e : Entry}
    (r : RegionAt spine idx v d e) (sound : e.Sound) (due : e.key≤NativeWarmKeys.exactKey (projected spine v))
    (rejected : ¬(r.group.dispatch v.path).Admits e.minimum) : e.status.uncorrected=true := by
  cases kind : e.status with
  | tentative | finite => rfl
  | admitted c => exact (rejected (NativeWarmResidency.admitted_later e sound kind (r.earlier c kind))).elim
  | beyond =>
    have scaled : ⊤≤NativeWarmKeys.exactKey (projected spine v) := by simpa only [Entry.key,kind] using due
    exact (not_le_of_gt (NativeWarmKeys.exact_lt_top _) scaled).elim
  | saved base c => exact (rejected ((saved_exact plan idx spine serial business fired r sound kind).mp due)).elim

/-- The physical test either certifies that every resident group is asleep,
returns the real donor and its admitting dispatch, or spends a previously
uncorrected proxy. The failure case leaves every donor ticket in place. -/
theorem inspect {g : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ} (plan : NativeSchedule.Plan σ g lo hi)
    (src : Source g) (idx : Index g) (spine : Spine g) (serial : Nat) (business : σ) {v : Visit g}
    (fired : v∈(NativeCutPatches.run plan idx serial business).2) {prior : Array Face} {snap : Snapshot}
    (active : Located 0 prior snap v) (s : Store n) (good : Good s) (dir : Vector Descriptor n)
    (regions : ∀i e,(hit : s.slots.get i=some e)→RegionAt spine idx v (dir.get i) e) :
    match test src.index snap (projected spine v) s dir with
    | .stop => ∀i e (hit : s.slots.get i=some e),¬((regions i e hit).group.dispatch v.path).Admits e.minimum
    | .release i cut => ∃e,∃hit : s.slots.get i=some e,cut=(regions i e hit).group.dispatch v.path ∧ cut.Admits e.minimum
    | .update act => ∃e,s.slots.get act.group=some e ∧ e.status.uncorrected=true ∧
        NativeWarmCharges.Admissible (some e) act.op := by
  let obs := projected spine v
  have regs (i e) (hit : s.slots.get i=some e) : NativeWarmHook.Describes spine idx (dir.get i) e :=
    let r := regions i e hit
    ⟨r.site,r.group,r.registered,r.box,r.sample,r.side,r.width⟩
  cases polled : NativeWarmMaster.poll s.master obs with
  | none =>
    simp only [test,show NativeWarmMaster.poll s.master (projected spine v)=none from polled]
    intro i e atI admit
    have hidden := (NativeWarmMaster.poll_none good.valid obs).mp polled i e.key
      (by simp only [good.agrees i,atI,Option.map_some])
    exact hidden (visible plan idx spine serial business fired (regions i e atI) (good.sound i e atI) admit)
  | some i =>
    have pass := NativeWarmMaster.poll_some good.valid polled
    obtain ⟨_,k,key,due⟩ := pass
    cases hit : s.slots.get i with
    | none => simp [good.agrees i,hit] at key
    | some e =>
      have names : e.key=k := Option.some.inj (by simpa only [good.agrees i,hit,Option.map_some] using key)
      subst k
      let r := regions i e hit
      have descriptor : dir.get i=⟨NativeGroupLookup.box r.group idx 0,offset r.site⟩ := by
        have mk (d : Descriptor) : (⟨d.box,d.sample⟩ : Descriptor)=d := rfl
        exact (mk _).symm.trans (congrArg₂ Descriptor.mk r.box r.sample)
      let bound := (NativeGroupLookup.localFrame r.group v.path).elim (r.group.dispatch v.path).endpoint Window.nominal
      have window : lookup src.index snap (dir.get i)=some ⟨bound,r.group.dispatch v.path⟩ := by
        exact (congrArg (lookup src.index snap) descriptor).trans (lookup_spec src idx r.group r.site (NativeGroupLookup.hanging_represents spine r.site r.group r.registered) active)
      have win : NativeWarmMaster.poll s.master (projected spine v)=some i := polled
      by_cases admitted : (r.group.dispatch v.path).Admits e.minimum
      · simp only [test,win,hit,window,ite_eq_left admitted]
        exact ⟨e,rfl,rfl,admitted⟩
      · simp only [test,win,hit,window,ite_eq_right admitted]
        let act : NativeWarmCharges.Action n := ⟨i,.reject bound (r.group.dispatch v.path)⟩
        have result : test src.index snap obs s dir=.update act := by
          simp only [test,polled,hit,window,ite_eq_right admitted,act]
        change test src.index snap (projected spine v) s dir=.update act at result
        rw [test_exact src idx spine active s dir regs] at result
        have legal := NativeWarmHook.update_legal plan idx spine serial business fired active s good dir regs act result
        change NativeWarmCharges.Admissible (s.slots.get i) (.reject bound (r.group.dispatch v.path)) at legal
        rw [hit] at legal
        exact ⟨e,rfl,corrected plan idx spine serial business fired r (good.sound i e hit) due admitted,legal⟩

/-- The observer uses the exit stored in the real leaf's path directory.
A central observer reads no frame. A hanging exit reads one frame. -/
def poll (source : NativeSoftBodyEulerQueries.Index) (snap : Snapshot) (exit : Option NativeWarmHook.Exit)
    (s : Store n) (dir : Vector Descriptor n) : Decision n :=
  (NativeWarmHook.observer snap.data snap.event.key exit).elim .stop (fun obs => test source snap obs s dir)

theorem poll_eq {g : MarkTree.Tree ℝ} {v : Visit g} (src : Source g) (idx : Index g) (spine : Spine g)
    {prior : Array Face} {snap : Snapshot} (active : Located 0 prior snap v)
    (exit : Option NativeWarmHook.Exit) (stored : exit=NativeWarmHook.exit spine idx v.path.site 0 0)
    (s : Store n) (dir : Vector Descriptor n) :
    poll src.index snap exit s dir=test src.index snap (projected spine v) s dir := by
  have atExit := NativeWarmHook.observer_exact spine idx v.path v.event.key 0 0 snap.data active.frames
  have observer : NativeWarmHook.observer snap.data snap.event.key exit=some (projected spine v) := by
    rw [stored,active.event,atExit]
    unfold NativeWarmProjection.projected
    generalize NativeWarmProjection.project spine v.path v.event.key=obs
    obtain ⟨cut,region⟩ := obs
    cases region <;> simp [NativeWarmHook.shift] at *
  simp only [poll,observer,Option.elim_some]

/-- Every physical leaf selected by the capped clock supplies a typed-plan
observation and a numerical snapshot for exactly the same fire and path. -/
theorem current {g : MarkTree.Tree ℝ} {p : NativeClockMachine.Parent k}
    (pos : NativeSoftBodyActiveFrames.Position g (.vertex b))
    (inside : NativeSoftBodyObservedPath.Embeds pos p) (key : ℝ) (event : ProxyCalendar.Fire)
    (picked : NativeColdObservation.selected p key=some event.key) :
    let v : Visit g := ⟨event,NativeCappedPatchedPaths.leaf pos.toPosition p.hi⟩
    (∃lo hi,NativeSoftBodyObservedPath.Occurs (NativeCutPatches.index g) lo hi v) ∧
    Located 0 pos.prior (sample pos p.hi event) v :=
  ⟨NativeSoftBodyObservedPath.observed pos inside event (NativeColdObservation.positioned p key picked),actual pos p.hi event⟩

end UndirectedSSSP.NativeSoftBodyWarmDispatch

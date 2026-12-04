import NativeWarmCharges

/-! The native warm hook obtains its observer projection and the winning group's
dispatch from the actual active frame store, then either passes the group to the
donor drain or issues one charged correction at its cached handle. -/

noncomputable section
namespace UndirectedSSSP.NativeWarmHook

open NativeCuts (Cut)
open NativeCutPatches (Index Path Visit)
open NativeWarmPaths (Spine)
open NativeWarmProjection (Position Region)
open NativeGroupCuts (Group hanging)
open NativeGroupLookup (Box Window)
open NativeCutTable (Face extent)
open NativeFrameRun (Frames Snapshot Located)
open NativeWarmResidency (Entry)
open NativeWarmCharges (Store Good Action)
open MarkTree (Site)

local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
local instance (c : Cut ℝ) (v : ℝ) : Decidable (c.Admits v) := by
  unfold Cut.Admits
  split <;> infer_instance

/-- The offset and side of an address's exit from a static heavy path can
be stored alongside its previously built heavy-path visit. -/
structure Exit where
  slot : Nat
  depth : Nat
  left : Bool

def exit : {g : MarkTree.Tree ℝ} → Spine g → Index g → Site g → Nat → Nat → Option Exit
  | _,.leaf _,.leaf _,.vertex _,_,_ => none
  | _,.left p,.node _ _ il _,.left x,base,depth => exit p il x (base+1) (depth+1)
  | _,.right p,.node lw _ _ ir,.right x,base,depth => exit p ir x (base+extent lw+2) (depth+1)
  | _,.left _,.node lw _ _ _,.right _,base,depth => some ⟨base+extent lw+1,depth+1,false⟩
  | _,.right _,.node lw _ _ _,.left _,base,depth => some ⟨base+extent lw+1,depth+1,true⟩

def observer (data : Array Face) (key : ℝ) : Option Exit → Option Position
  | none => some (.central key)
  | some e => data[e.slot]?.map fun face => if e.left then ⟨face.later,.left e.depth⟩ else ⟨face.earlier,.right e.depth⟩

def shift (p : Position) (depth : Nat) : Position :=
  {p with region := match p.region with
    | .left d => .left (depth+d)
    | .right d => .right (depth+d)
    | .central => .central}

private theorem shift_step (p : Position) (d : Nat) : shift p (d+1) = shift p.deeper d := by
  obtain ⟨cut,side⟩ := p
  cases side <;> simp [shift,Position.deeper,Region.deeper] <;> omega

theorem observer_exact {g : MarkTree.Tree ℝ} (p : Spine g) (idx : Index g) (path : Path g) (key : ℝ)
    (base depth : Nat) (data : Array Face) (live : Frames path base data) :
    observer data key (exit p idx path.site base depth) = some (shift (NativeWarmProjection.project p path key) depth) := by
  induction p generalizing base depth with
  | leaf =>
    cases path
    cases idx
    rfl
  | left p ih =>
    cases idx with
    | node lw rw il ir =>
      cases path with
      | left cell wl wr localPath =>
        simpa only [Path.site,exit,NativeWarmProjection.project,←shift_step] using
          ih il localPath (base+1) (depth+1) live.2
      | right cell wl wr localPath =>
        have seen := live.1
        simp [Path.site,exit,observer,NativeWarmProjection.project,shift,Position.right,NativeCutTable.extent_exact,
          show data[base+NativeClockLCA.size _+1]?=some (NativeCutTable.fromCell cell) by
            simpa [NativeCutTable.extent_exact] using seen,NativeCutTable.fromCell]
  | right p ih =>
    cases idx with
    | node lw rw il ir =>
      cases path with
      | right cell wl wr localPath =>
        have nested := ih ir localPath (base+extent wl+2) (depth+1) live.2
        simpa only [Path.site,exit,NativeWarmProjection.project,NativeCutTable.extent_exact,←shift_step] using nested
      | left cell wl wr localPath =>
        have seen := live.1
        simp [Path.site,exit,observer,NativeWarmProjection.project,shift,Position.left,NativeCutTable.extent_exact,
          show data[base+NativeClockLCA.size _+1]?=some (NativeCutTable.fromCell cell) by
            simpa [NativeCutTable.extent_exact] using seen,NativeCutTable.fromCell]

def side : {g : MarkTree.Tree ℝ} → Group g → Bool
  | _,.first => true
  | _,.last => false
  | _,.left a | _,.right a => side a

def pitch : {g : MarkTree.Tree ℝ} → Group g → ℝ
  | .join _ w _,.first | .join _ w _,.last => w
  | _,.left a | _,.right a => pitch a

private theorem stack_frame {g : MarkTree.Tree ℝ} (p : Spine g) (path : Path g) (x : Site g)
    (a : Group g) (registered : hanging p x=some a) (win : Window)
    (hit : NativeGroupLookup.localFrame a path=some win) :
    ∃ r ∈ NativeWarmCorrection.stack p path, r.cell.nominal=win.nominal ∧ r.dispatch=win.cut ∧
      r.leftGroup=side a ∧ r.cell.width=pitch a := by
  induction p with
  | leaf => cases x; contradiction
  | left p ih =>
    cases x with
    | right _ =>
      obtain rfl := Option.some.inj registered
      cases path <;> obtain rfl := Option.some.inj hit <;> exact ⟨_,List.mem_cons_self,rfl,rfl,rfl,rfl⟩
    | left x =>
      obtain ⟨child,old,rfl⟩ := Option.map_eq_some_iff.mp registered
      cases path with
      | right => contradiction
      | left cell wl wr sub =>
        obtain ⟨rec,seen,rest⟩ := ih sub x child old hit
        exact ⟨rec,List.mem_cons_of_mem _ seen,rest⟩
  | right p ih =>
    cases x with
    | left _ =>
      obtain rfl := Option.some.inj registered
      cases path <;> obtain rfl := Option.some.inj hit <;> exact ⟨_,List.mem_cons_self,rfl,rfl,rfl,rfl⟩
    | right x =>
      obtain ⟨child,old,rfl⟩ := Option.map_eq_some_iff.mp registered
      cases path with
      | left => contradiction
      | right cell wl wr sub =>
        obtain ⟨rec,seen,rest⟩ := ih sub x child old hit
        exact ⟨rec,List.mem_cons_of_mem _ seen,rest⟩

private theorem absent_deeper {g : MarkTree.Tree ℝ} (p : Spine g) (path : Path g) (x : Site g)
    (a : Group g) (registered : hanging p x=some a) (empty : NativeGroupLookup.localFrame a path=none) :
    p.position path.site < p.position x := by
  induction p with
  | leaf => cases x; contradiction
  | left p ih =>
    cases x with
    | right _ => obtain rfl := Option.some.inj registered; cases path <;> contradiction
    | left x =>
      obtain ⟨child,old,rfl⟩ := Option.map_eq_some_iff.mp registered
      cases path with
      | left cell wl wr sub => exact Nat.succ_lt_succ (ih sub x child old empty)
      | right =>
        have pos : 0 < p.position x := by cases p <;> cases x <;> simp [Spine.position]
        simpa [Path.site,Spine.position] using pos
  | right p ih =>
    cases x with
    | left _ => obtain rfl := Option.some.inj registered; cases path <;> contradiction
    | right x =>
      obtain ⟨child,old,rfl⟩ := Option.map_eq_some_iff.mp registered
      cases path with
      | right cell wl wr sub => exact Nat.succ_lt_succ (ih sub x child old empty)
      | left =>
        have pos : 0 < p.position x := by cases p <;> cases x <;> simp [Spine.position]
        simpa [Path.site,Spine.position] using pos

structure Descriptor where
  box : Box
  sample : Nat

inductive Decision (n : Nat) where
  | stop
  | release (group : HandledHeap.Site n) (dispatch : Cut ℝ)
  | update (action : Action n)

def test (oracle : NativeClockLCA.Index g) (snap : Snapshot) (p : Position) (s : Store n)
    (directory : Vector Descriptor n) : Decision n :=
  match NativeWarmMaster.poll s.master p with
  | none => .stop
  | some x =>
    match s.slots.get x with
    | none => .stop
    | some e =>
      let record := directory.get x
      match NativeGroupLookup.lookup oracle snap record.box record.sample with
      | none => .stop
      | some win =>
        if win.cut.Admits e.minimum then .release x win.cut
        else .update ⟨x,.reject win.nominal win.cut⟩

/-- The cached representative, addressed group and donor metadata correspond
to a registered native ticket and its static hanging region. -/
def Describes {g : MarkTree.Tree ℝ} (p : Spine g) (idx : Index g) (record : Descriptor) (e : Entry) : Prop :=
  ∃ (x : Site g) (a : Group g), hanging p x = some a ∧ record.box=NativeGroupLookup.box a idx 0 ∧
    record.sample=NativeClockLCA.offset x ∧ e.left=side a ∧ e.width=pitch a

private theorem fresh_key (e : Entry) (uncorrected : e.status.uncorrected=true) :
    e.key=NativeWarmKeys.tentativeKey (NativeWarmCorrection.tentative e.left e.width e.minimum) := by
  cases h : e.status <;> simp [h,NativeWarmResidency.Status.uncorrected] at uncorrected <;> simp [Entry.key,h]

/-- Every corrective instruction issued by a real callback satisfies the
numerical precondition of the amortized master ledger at that same instant. -/
theorem update_legal {g : MarkTree.Tree ℝ} {lo : ℝ} {hi : Cut ℝ} (plan : NativeSchedule.Plan σ g lo hi)
    (idx : Index g) (p : Spine g) (serial : Nat) (business : σ) {v : Visit g}
    (fired : v ∈ (NativeCutPatches.run plan idx serial business).2) {prior : Array Face} {snap : Snapshot}
    (live : Located 0 prior snap v) (s : Store n) (good : Good s) (dir : Vector Descriptor n)
    (registered : ∀ x e, s.slots.get x=some e → Describes p idx (dir.get x) e) (action : Action n)
    (selected : test (NativeClockLCA.prepare g) snap (NativeWarmProjection.projected p v) s dir=.update action) :
    NativeWarmCharges.Admissible (s.slots.get action.group) action.op := by
  unfold test at selected
  split at selected
  · contradiction
  · rename_i slot found
    split at selected
    · contradiction
    · rename_i entry current
      obtain ⟨x,a,hg,cached,sample,which,width⟩ := registered slot entry current
      obtain ⟨_,k,read,pass⟩ := NativeWarmMaster.poll_some good.valid found
      have key := good.agrees slot
      rw [current,Option.map_some] at key
      obtain rfl := Option.some.inj (key.symm.trans read)
      have exactView := NativeGroupLookup.lookup_exact idx a x (NativeGroupLookup.hanging_represents p x a hg) live
      dsimp only at selected
      rw [cached,sample,exactView] at selected
      dsimp only at selected
      split at selected
      · contradiction
      · rename_i failed
        obtain rfl := Decision.update.inj selected
        change NativeWarmCharges.Admissible (s.slots.get slot) (.reject _ _)
        rw [current]
        intro fresh
        rw [fresh_key entry fresh] at pass
        cases atExit : NativeGroupLookup.localFrame a v.path with
        | some win =>
          obtain ⟨r,seen,base,dispatch,sideOk,widthOk⟩ := stack_frame p v.path x a hg win atExit
          have agrees := NativeGroupLookup.local_correct a v.path atExit
          have physical := NativeWarmCorrection.stack_located plan idx p serial business v fired r seen
          have claim := NativeWarmResidency.reject_stack entry physical (which.trans sideOk.symm)
            (width.trans widthOk.symm) pass (by rwa [dispatch,agrees])
          simpa [atExit,base,dispatch,agrees] using claim
        | none =>
          have deep := absent_deeper p v.path x a hg atExit
          have dispatch := NativeGroupCuts.deeper_dispatch p v.path x a hg deep
          have projected := NativeWarmCorrection.cold_cut p v x deep
          have claim := NativeWarmResidency.reject_deeper entry p v x deep (good.sound slot entry current).1 pass
            (by simpa [Visit.reading,←dispatch] using failed)
          simpa [atExit,Visit.reading,projected,dispatch] using claim

end UndirectedSSSP.NativeWarmHook

import NativeSoftBodyWarmDispatch
import NativeSoftBodyRestrictedObservation
import NativeSoftBodyWarmProgram

/-! Compressed body groups probe the original fused frame registers. A
retained branching node reads its physical register through the owner
directory. Off-stack groups read the physical LCA of one representative
using the common Euler table. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyFusedRegions
open NativeVirtualTree (View)
open NativeCuts (Cut)
open NativeCutPatches (Path Visit Index)
open NativeGroupCuts (Group)
open NativeGroupLookup (Box Window localFrame box box_bounds represents)
open NativeCutTable (Face extent)
open NativeClockLCA (size offset)
open NativeCappedFrameQuery (Located)
open NativeSoftBodyRestrictedObservation (Tracks)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock

def lift : {g : MarkTree.Tree ℝ} → (v : View g) → Group v.tree → Group g
  | _,.leaf _,a => nomatch a
  | _,.left v,a => .left (lift v a)
  | _,.right v,a => .right (lift v a)
  | .join _ w _,.fork v u,a => by
    change Group (.join v.tree w u.tree) at a
    cases a with
    | first => exact .first
    | last => exact .last
    | left b => exact .left (lift v b)
    | right b => exact .right (lift u b)

theorem projected {g : MarkTree.Tree ℝ} {v : View g} {p : Path g} {q : Path v.tree}
    (trace : Tracks v p q) (a : Group v.tree) :
    localFrame (lift v a) p=localFrame a q ∧ (lift v a).dispatch p=a.dispatch q := by
  induction trace with
  | leaf => cases a
  | unaryLeft _ ih | unaryRight _ ih => exact ih a
  | forkLeft _ ih =>
    cases a with
    | first | last | right => exact ⟨rfl,rfl⟩
    | left a => exact ih a
  | forkRight _ ih =>
    cases a with
    | first | last | left => exact ⟨rfl,rfl⟩
    | right a => exact ih a

theorem represents_lift (v : View g) (a : Group v.tree) (x : Site v.tree) (inside : represents a x) :
    represents (lift v a) (v.site x) := by
  induction v with
  | leaf => cases a
  | left _ ih | right _ ih => exact ih a x inside
  | fork l r il ir =>
    cases a with
    | first | last => trivial
    | left a => cases x with
      | right => contradiction
      | left x => exact il a x inside
    | right a => cases x with
      | left => contradiction
      | right x => exact ir a x inside

def peek (b : Box) (whereAt : Nat) (get : Nat→Option Face) : Option Window :=
  if b.first≤whereAt ∧ whereAt<b.stop then
    (get b.middle).map fun f => ⟨f.nominal,if b.left || b.middle<whereAt then f.earlier else f.later⟩
  else none

theorem peek_exact {g : MarkTree.Tree ℝ} (a : Group g) (idx : Index g) (path : Path g)
    (base : Nat) (get : Nat→Option Face) (active : Located get path base) :
    peek (box a idx base) (base+offset path.site) get = localFrame a path := by
  induction a generalizing base with
  | @first l r w | @last l r w =>
    cases idx with
    | node lw rw il ir =>
      cases path with
      | left cell wl wr sub =>
        have inL := NativeClockLCA.offset_lt sub.site
        have seen := active.1
        simp only [box,peek,localFrame,Path.site,offset,NativeCutTable.extent_exact]
        rw [ite_eq_left (by omega),seen]
        simp [NativeCutTable.fromCell,show ¬ base+size l+1 < base+(1+offset sub.site) by omega]
      | right cell wl wr sub =>
        have inR := NativeClockLCA.offset_lt sub.site
        have seen := active.1
        simp only [box,peek,localFrame,Path.site,offset,NativeCutTable.extent_exact]
        rw [ite_eq_left (by omega),seen]
        simp [NativeCutTable.fromCell,show base+size l+1 < base+(size l+2+offset sub.site) by omega]
  | @left l r w a ih =>
    cases idx with
    | node lw rw il ir =>
      cases path with
      | left cell wl wr sub =>
        simpa only [box,localFrame,Path.site,offset,Nat.add_assoc] using ih il sub (base+1) active.2
      | right cell wl wr sub =>
        have bounds := (box_bounds a il (base+1)).2
        simp only [box,peek,localFrame,Path.site,offset]
        rw [ite_eq_right (by omega)]
  | @right l r w a ih =>
    cases idx with
    | node lw rw il ir =>
      cases path with
      | left cell wl wr sub =>
        have bounds := (box_bounds a ir (base+extent lw+2)).1
        have endAt := NativeClockLCA.offset_lt sub.site
        simp only [box,peek,localFrame,Path.site,offset]
        rw [ite_eq_right (by rw [NativeCutTable.extent_exact] at bounds ⊢; omega)]
      | right cell wl wr sub =>
        have nested := ih ir sub (base+NativeClockLCA.size l+2) active.2
        simpa only [box,localFrame,Path.site,offset,NativeCutTable.extent_exact,Nat.add_assoc] using nested

structure Descriptor where
  range : Box
  sample : Nat

def describe (view : View g) (idx : Index g) (a : Group view.tree) (x : Site view.tree) : Descriptor :=
  ⟨box (lift view a) idx 0,offset (view.site x)⟩

def window (src : NativeSoftBodyEulerQueries.Index) (directory : Array Nat) (frames : Array Face)
    (whereAt : Nat) (record : Descriptor) : Option Window :=
  let get := NativeCappedFrameQuery.word directory frames
  match peek record.range whereAt get with
  | some w => some w
  | none =>
    (NativeSoftBodyFrameRead.read src directory frames whereAt record.sample).map fun c => ⟨c.endpoint,c⟩

theorem window_exact {g : MarkTree.Tree ℝ} (v : View g) (src : NativeSoftBodyActiveFrames.Source g)
    (idx : Index g) (spine : NativeWarmPaths.Spine v.tree) (a : Group v.tree) (x : Site v.tree)
    (member : NativeGroupCuts.hanging spine x=some a)
    (physical : NativeColdGeometry.View A none g) (native : Path g) (local_ : Path v.tree)
    (trace : Tracks v native local_) (data : Array Face) (live : NativeCappedFrameQuery.Live data physical native 0) :
    window src.index (NativeCappedFrameOwners.build physical (NativeCutPatches.index g)) data
      (offset native.site) (describe v idx a x) =
    some ⟨(localFrame a local_).elim (a.dispatch local_).endpoint Window.nominal,a.dispatch local_⟩ := by
  let dir := NativeCappedFrameOwners.build physical (NativeCutPatches.index g)
  have stored := NativeCappedFrameQuery.located dir data physical native 0 0
    (NativeCappedFrameOwners.valid physical (NativeCutPatches.index g)) live
  have seen := peek_exact (lift v a) idx native 0 _ stored
  have pair := projected trace a
  simp only [Nat.zero_add,pair.1] at seen
  simp only [dir] at seen
  simp only [window,describe,seen]
  cases on : localFrame a local_ with
  | some f =>
    have eq := NativeGroupLookup.local_correct a local_ on
    obtain ⟨b,c⟩ := f
    simp
    exact eq
  | none =>
    have deep := NativeWarmHook.absent_deeper spine local_ x a member on
    have fallback := (trace.actual.2 x).symm.trans (NativeGroupCuts.deeper_dispatch spine local_ x a member deep).symm
    have read_ := NativeSoftBodyFrameRead.actual physical (NativeCutPatches.index g) data native live (v.site x)
    simp only [src.exact,read_,Option.map_some,Option.elim_none]
    rw [fallback]


open NativeWarmPaths (Spine)
open NativeWarmProjection (Position project)
open NativeWarmHook (Exit shift Decision)

private def branch {l r : MarkTree.Tree ℝ} {w : ℝ}
    (lc : Spine l→Site l→Nat→Option Exit) (rc : Spine r→Site r→Nat→Option Exit)
    (middle : Nat) : Spine (.join l w r)→Site (.join l w r)→Nat→Option Exit
  | .left p,.left x,d => lc p x (d+1)
  | .left _,.right _,d => some ⟨middle,d+1,false⟩
  | .right _,.left _,d => some ⟨middle,d+1,true⟩
  | .right p,.right x,d => rc p x (d+1)

/-- The original register address for the single exit at the current
compressed heavy path. The cached row includes the compressed depth. -/
def exit : {g : MarkTree.Tree ℝ} → (v : View g) → Index g → Nat → Spine v.tree→Site v.tree→Nat→Option Exit
  | _,.leaf _,_,_ => fun _ _ _ => none
  | _,.left v,.node _ _ li _,base => exit v li (base+1)
  | _,.right v,.node lw _ _ ri,base => exit v ri (base+extent lw+2)
  | _,.fork l r,.node lw _ li ri,base =>
    branch (exit l li (base+1)) (exit r ri (base+extent lw+2)) (base+extent lw+1)

def observe (get : Nat→Option Face) (key : ℝ) : Option Exit→Option Position
  | none => some (.central key)
  | some e => (get e.slot).map fun f => if e.left then ⟨f.later,.left e.depth⟩ else ⟨f.earlier,.right e.depth⟩

private theorem deeper (p : Position) (d : Nat) : shift p (d+1)=shift p.deeper d := by
  obtain ⟨cut,side⟩ := p
  cases side <;> simp [shift,Position.deeper,NativeWarmProjection.Region.deeper] <;> omega

theorem observe_exact {g : MarkTree.Tree ℝ} {v : View g} {native : Path g} {local_ : Path v.tree}
    (trace : Tracks v native local_) (idx : Index g) (base d : Nat) (spine : Spine v.tree)
    (key : ℝ) (get : Nat→Option Face) (live : Located get native base) :
    observe get key (exit v idx base spine local_.site d)=some (shift (project spine local_ key) d) := by
  induction trace generalizing base d with
  | leaf b cut =>
    cases idx;cases spine;rfl
  | unaryLeft t ih =>
    cases idx with
    | node lw rw li ri => exact ih li (base+1) d spine live.2
  | unaryRight t ih =>
    cases idx with
    | node lw rw li ri =>
      simp only [exit,NativeCutTable.extent_exact]
      exact ih ri _ d spine live.2
  | @forkLeft l r a b sub localPath cell wl wr t ih =>
    cases idx with
    | node lw rw li ri =>
      cases spine with
      | left p =>
        change observe get key (exit a li (base+1) p localPath.site (d+1))=some (shift (project p localPath key).deeper d)
        rw [←deeper];exact ih li (base+1) (d+1) p live.2
      | right p =>
        change (get (base+extent lw+1)).map (fun f => (⟨f.later,.left (d+1)⟩ : Position))=some (shift (.left cell.lower) d)
        rw [NativeCutTable.extent_exact,live.1];rfl
  | @forkRight l r a b sub localPath cell wl wr t ih =>
    cases idx with
    | node lw rw li ri =>
      cases spine with
      | left p =>
        change (get (base+extent lw+1)).map (fun f => (⟨f.earlier,.right (d+1)⟩ : Position))=some (shift (.right cell.rightCut) d)
        rw [NativeCutTable.extent_exact,live.1];rfl
      | right p =>
        change observe get key (exit b ri (base+extent lw+2) p localPath.site (d+1))=some (shift (project p localPath key).deeper d)
        rw [NativeCutTable.extent_exact,←deeper];exact ih ri _ (d+1) p live.2

local instance (c : Cut ℝ) (z : ℝ) : Decidable (c.Admits z) := by unfold Cut.Admits;split <;> infer_instance

def test (src : NativeSoftBodyEulerQueries.Index) (directory : Array Nat) (frames : Array Face)
    (whereAt : Nat) (obs : Position) (s : NativeWarmCharges.Store n) (dir : Vector Descriptor n) : Decision n :=
  match NativeWarmMaster.poll s.master obs with
  | none => .stop
  | some i =>
    match s.slots.get i with
    | none => .stop
    | some e =>
      match window src directory frames whereAt (dir.get i) with
      | none => .stop
      | some w =>
        if w.cut.Admits e.minimum then .release i w.cut else .update ⟨i,.reject w.nominal w.cut⟩

def poll (src : NativeSoftBodyEulerQueries.Index) (owners : Array Nat) (frames : Array Face)
    (whereAt : Nat) (key : ℝ) (site : Option Exit) (s : NativeWarmCharges.Store n) (dir : Vector Descriptor n) : Decision n :=
  (observe (NativeCappedFrameQuery.word owners frames) key site).elim .stop (fun obs => test src owners frames whereAt obs s dir)

private theorem pair_member {R : α→β→Prop} {xs ys} (pairs : List.Forall₂ R xs ys)
    {y : β} (hy : y∈ys) : ∃x,R x y := by
  induction pairs with
  | nil => cases hy
  | cons h _ ih =>
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ⟨_,h⟩
    · exact ih hy

/-- Inspect the live registers of the original clock program for a donor
on a compressed body path. Every lookup in the command uses the original
root's shared Euler index and the current mutable packet frames. -/
theorem inspect {g : MarkTree.Tree ℝ} (v : View g) (src : NativeSoftBodyActiveFrames.Source g)
    (idx : Index g) (spine : Spine v.tree) (physical : NativeColdGeometry.View A none g)
    (native : Path g) (local_ : Path v.tree) (track : Tracks v native local_)
    (data : Array Face) (live : NativeCappedFrameQuery.Live data physical native 0)
    (f : ProxyCalendar.Fire) {lo : ℝ} {hi : Cut ℝ} (plan : NativeSchedule.Plan σ v.tree lo hi)
    (subidx : Index v.tree) (serial : Nat) (state : σ)
    (fired : (⟨f,local_⟩ : Visit v.tree)∈(NativeCutPatches.run plan subidx serial state).2)
    (s : NativeWarmCharges.Store n) (good : NativeWarmCharges.Good s)
    (dir : Vector Descriptor n) (logical : Vector NativeWarmHook.Descriptor n)
    (regions : ∀i e,(hit : s.slots.get i=some e)→NativeSoftBodyWarmDispatch.RegionAt spine subidx ⟨f,local_⟩ (logical.get i) e)
    (installed : ∀i e (hit : s.slots.get i=some e),dir.get i=describe v idx (regions i e hit).group (regions i e hit).site)
    (site : Option Exit) (stored : site=exit v idx 0 spine local_.site 0) :
    match poll src.index (NativeCappedFrameOwners.build physical (NativeCutPatches.index g)) data
        (offset native.site) f.key site s dir with
    | .stop => ∀i e (hit : s.slots.get i=some e),¬((regions i e hit).group.dispatch local_).Admits e.minimum
    | .release i cut => ∃e,∃hit : s.slots.get i=some e,cut=(regions i e hit).group.dispatch local_ ∧ cut.Admits e.minimum
    | .update act => ∃e,s.slots.get act.group=some e ∧ e.status.uncorrected=true ∧
        NativeWarmCharges.Admissible (some e) act.op := by
  let owner := NativeCappedFrameOwners.build physical (NativeCutPatches.index g)
  let obs := project spine local_ f.key
  have current := NativeCappedFrameQuery.located owner data physical native 0 0
    (NativeCappedFrameOwners.valid physical (NativeCutPatches.index g)) live
  have aligned := observe_exact track idx 0 0 spine f.key _ current
  have equal : shift obs 0=obs := by
    obtain ⟨c,r⟩ := obs
    cases r <;> simp [shift]
  rw [←stored,equal] at aligned
  let blank : Array Face := Array.replicate (size v.tree) ⟨hi,hi,lo⟩
  have frames := (NativeFrameRun.correct id plan subidx 0 blank serial state (by simp [blank])).2.2.2
  obtain ⟨_,snap,_,located⟩ := pair_member frames fired
  let sub := NativeSoftBodyActiveFrames.source v.tree
  have reads (i e) (hit : s.slots.get i=some e) :
      window src.index owner data (offset native.site) (dir.get i)=
      NativeSoftBodyWarmDispatch.lookup sub.index snap (logical.get i) := by
    let r := regions i e hit
    have named : logical.get i=⟨box r.group subidx 0,offset r.site⟩ :=
      congrArg₂ NativeWarmHook.Descriptor.mk r.box r.sample
    have other := (congrArg (NativeSoftBodyWarmDispatch.lookup sub.index snap) named).trans
      (NativeSoftBodyWarmDispatch.lookup_spec sub subidx r.group r.site
        (NativeGroupLookup.hanging_represents spine r.site r.group r.registered) located)
    exact ((congrArg (window src.index owner data (offset native.site)) (installed i e hit)).trans
      (window_exact v src idx spine r.group r.site r.registered physical native local_ track data live)).trans other.symm
  have same : test src.index owner data (offset native.site) obs s dir=
      NativeSoftBodyWarmDispatch.test sub.index snap obs s logical := by
    unfold test NativeSoftBodyWarmDispatch.test
    cases polled : NativeWarmMaster.poll s.master obs with
    | none => rfl
    | some i =>
      cases hit : s.slots.get i with
      | none => simp only [hit]
      | some e =>
        simp only [hit,reads i e hit]
        cases lookup : NativeSoftBodyWarmDispatch.lookup sub.index snap (logical.get i) with
        | none => rfl
        | some w => by_cases pass : w.cut.Admits e.minimum <;> simp only [pass,ite_true,ite_false]
  change (match (observe (NativeCappedFrameQuery.word owner data) f.key site).elim .stop
    (fun o => test src.index owner data (offset native.site) o s dir) with
    | .stop => _
    | .release i cut => _
    | .update act => _)
  rw [aligned,Option.elim_some,same]
  exact NativeSoftBodyWarmDispatch.inspect plan sub subidx spine serial state fired located s good logical regions

end UndirectedSSSP.NativeSoftBodyFusedRegions

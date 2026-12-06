import NativeSoftBodyFusedRegions

/-! Select the warm master directly on the shared physical frame bank.
Each heavy path retains the physical offset of its central leaf. A hanging
observer's cut against that leaf is precisely its projected exit face.
The remaining side and depth are static words of its hook. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyFusedMaster
open NativeCutPatches (Path Visit Index)
open NativeVirtualTree (View)
open NativeWarmProjection (Region Position project projected region)
open NativeWarmPaths (Spine)
open NativeGroupCuts (Group hanging)
open NativeSoftBodyFusedRegions (Descriptor describe window)
open NativeSoftBodyRestrictedObservation (Tracks)
open NativeWarmCharges (Store)
open NativeCutTable (Face)
open NativeClockLCA (offset)
open MarkTree (Site)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
local instance (c : NativeCuts.Cut ℝ) (v : ℝ) : Decidable (c.Admits v) := by
  unfold NativeCuts.Cut.Admits;split <;> infer_instance

def center : {g : MarkTree.Tree ℝ} → Spine g → Site g
  | _,.leaf b => .vertex b
  | _,.left p => .left (center p)
  | _,.right p => .right (center p)

def coordinate (r : Region) (key : ℝ) (cut : NativeCuts.Cut ℝ) : Position :=
  match r with
  | .central => .central key
  | .left d => ⟨cut,.left d⟩
  | .right d => ⟨cut,.right d⟩

private theorem descend (r : Region) (key : ℝ) (cut : NativeCuts.Cut ℝ) :
    coordinate r.deeper key cut=(coordinate r key cut).deeper := by cases r <;> rfl

theorem coordinate_exact (p : Spine g) (path : Path g) (key : ℝ) :
    coordinate (region p path.site) key (path.cuts (center p))=project p path key := by
  induction p with
  | leaf => cases path;rfl
  | left p ih =>
    cases path with
    | left f lw rw tail =>
      change coordinate (region p tail.site).deeper key (tail.cuts (center p))=_
      rw [descend,ih];rfl
    | right => rfl
  | right p ih =>
    cases path with
    | left => rfl
    | right f lw rw tail =>
      change coordinate (region p tail.site).deeper key (tail.cuts (center p))=_
      rw [descend,ih];rfl

structure Hook where
  side : Region
  centerSlot : Nat

def hook (v : View g) (p : Spine v.tree) (x : Site v.tree) : Hook :=
  ⟨region p x,offset (v.site (center p))⟩

def observation (src : NativeSoftBodyEulerQueries.Index) (dir : Array Nat) (data : Array Face)
    (whereAt : Nat) (key : ℝ) (h : Hook) : Option Position :=
  match h.side with
  | .central => some (.central key)
  | r => (NativeSoftBodyFrameRead.read src dir data whereAt h.centerSlot).map (coordinate r key)

theorem observed (v : View g) (src : NativeSoftBodyActiveFrames.Source g) (p : Spine v.tree)
    (physical : NativeColdGeometry.View A none g) (path : Path g) (local_ : Path v.tree)
    (tracks : Tracks v path local_) (data : Array Face) (live : NativeCappedFrameQuery.Live data physical path 0) (key : ℝ) :
    observation src.index (NativeCappedFrameOwners.build physical (NativeCutPatches.index g)) data
      (offset path.site) key (hook v p local_.site)=some (project p local_ key) := by
  have read_ := NativeSoftBodyFrameRead.actual physical (NativeCutPatches.index g) data path live (v.site (center p))
  rw [←tracks.actual.2] at read_
  rw [←coordinate_exact]
  cases side : region p local_.site <;> simp only [observation,hook,side,coordinate,src.exact,read_,Option.map_some]

def inspect (src : NativeSoftBodyEulerQueries.Index) (dir : Array Nat) (data : Array Face) (whereAt : Nat)
    (key : ℝ) (h : Hook) (s : Store n) (groups : Vector Descriptor n) : NativeWarmHook.Decision n :=
  match observation src dir data whereAt key h with
  | none => .stop
  | some obs =>
    match NativeWarmMaster.poll s.master obs with
    | none => .stop
    | some i =>
      match s.slots.get i with
      | none => .stop
      | some e =>
        match window src dir data whereAt (groups.get i) with
        | none => .stop
        | some w =>
          if w.cut.Admits e.minimum then .release i w.cut else .update ⟨i,.reject w.nominal w.cut⟩

theorem update_shape (src : NativeSoftBodyEulerQueries.Index) (dir : Array Nat) (data : Array Face) (whereAt : Nat)
    (key : ℝ) (h : Hook) (s : Store n) (groups : Vector Descriptor n) (a : NativeWarmCharges.Action n)
    (used : inspect src dir data whereAt key h s groups=.update a) :
    ∃base cut,a.op=.reject base cut := by
  unfold inspect at used
  repeat' split at used
  all_goals first | contradiction | cases used; exact ⟨_,_,rfl⟩

theorem release_min (src : NativeSoftBodyEulerQueries.Index) (dir : Array Nat) (data : Array Face) (whereAt : Nat)
    (key : ℝ) (h : Hook) (s : Store n) (groups : Vector Descriptor n) (i : Fin n) (cut : NativeCuts.Cut ℝ)
    (used : inspect src dir data whereAt key h s groups=.release i cut) :
    ∃e,s.slots.get i=some e ∧ cut.Admits e.minimum := by
  unfold inspect at used
  repeat' split at used
  all_goals first | contradiction | cases used; exact ⟨_,by assumption,by assumption⟩

/-- Fused inspection uses only numerical addresses. Its equality with the
compressed hook follows for every physical frame bank emitted by the
retained traversal, including on-stack and off-stack groups. -/
theorem inspect_exact (v : View g) (src : NativeSoftBodyActiveFrames.Source g) (p : Spine v.tree)
    (physical : NativeColdGeometry.View A none g) (path : Path g) (local_ : Visit v.tree)
    (tracks : Tracks v path local_.path) (data : Array Face) (live : NativeCappedFrameQuery.Live data physical path 0)
    (idx : Index v.tree) {prior : Array Face} (snap : NativeFrameRun.Snapshot) (located : NativeFrameRun.Located 0 prior snap local_)
    (s : Store n) (groups : Vector Descriptor n) (native : Vector NativeWarmHook.Descriptor n)
    (stored : ∀i e,s.slots.get i=some e → ∃(a : Group v.tree) (x : Site v.tree),
      hanging p x=some a ∧ groups.get i=describe v (NativeCutPatches.index g) a x ∧
      native.get i=⟨NativeGroupLookup.box a idx 0,offset x⟩) :
    inspect src.index (NativeCappedFrameOwners.build physical (NativeCutPatches.index g)) data (offset path.site)
      local_.event.key (hook v p local_.path.site) s groups=
      NativeWarmHook.test (NativeClockLCA.prepare v.tree) snap (projected p local_) s native := by
  have obs := observed v src p physical path local_.path tracks data live local_.event.key
  change _=some (projected p local_) at obs
  simp only [inspect,obs,NativeWarmHook.test]
  cases winner : NativeWarmMaster.poll s.master (projected p local_) with
  | none => rfl
  | some i =>
    cases seen : s.slots.get i with
    | none => simp only [seen]
    | some e =>
      obtain ⟨a,x,member,actual,virtual_⟩ := stored i e seen
      by_cases paid : (a.dispatch local_.path).Admits e.minimum <;> simp only [seen,actual,virtual_,paid,↓reduceIte,NativeSoftBodyFusedRegions.window_exact v src (NativeCutPatches.index g) p a x member physical path local_.path tracks data live,
        NativeGroupLookup.lookup_exact idx a x (NativeGroupLookup.hanging_represents p x a member) located]

end UndirectedSSSP.NativeSoftBodyFusedMaster

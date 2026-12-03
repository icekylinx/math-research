import NativePhysicalCalendar
import MarkedMST
import ArchiveRoot

/-! A reference materialization for one connected positive input. The
selected numbered MST supplies native node widths, typed ticket placements,
and a finite horizon witnessed by original tree walks. -/

noncomputable section

namespace UndirectedSSSP.NativeRootLayout

open scoped NNReal
open OriginalSSSP (Edges)
open OriginalOutput (Incident OriginalWalk)
open NativePhysicalCalendar (Addressing State)
open NativeSchedule (Layout lowerCut)
open NativeCuts (Clock Cut)
open MarkTree (Site)
open LocalCopies (Copy)
open ProxyCalendar.ObservedForest (barrier)

local instance : Clock ℝ := ProxyCalendar.realClock

variable {n m : Nat}

abbrev Connected (es : Edges n m) := TruncatedPrim.Connected (TruncatedPrim.tagged (NativeGrid.record es))

structure Input (n m : Nat) where
  edges : Edges n m
  source : Fin n
  marked : Fin n → Bool
  connected : Connected edges
  positive : ∀ i, 0 < (edges.get i).weight

abbrev Input.numbered (input : Input n m) := NativeGrid.record input.edges

def Input.mst (input : Input n m) := MarkedMST.selectedTree input.numbered input.connected input.source

def Input.weightedTree (input : Input n m) : MarkTree.Tree ℝ≥0 := MarkedMST.erase input.numbered input.marked input.mst.tree

def Input.site (input : Input n m) : Fin n ≃ Site input.weightedTree :=
  (MarkedMST.permutation input.numbered input.marked input.mst).symm

def realTree : MarkTree.Tree ℝ≥0 → MarkTree.Tree ℝ
  | .vertex m => .vertex m
  | .join left w right => .join (realTree left) w (realTree right)

def toRealSite : {tree : MarkTree.Tree ℝ≥0} → Site tree → Site (realTree tree)
  | _, .vertex m => .vertex m
  | _, .left x => .left (toRealSite x)
  | _, .right x => .right (toRealSite x)

def ofRealSite : (tree : MarkTree.Tree ℝ≥0) → Site (realTree tree) → Site tree
  | .vertex m, .vertex _ => .vertex m
  | .join l _ _, .left x => .left (ofRealSite l x)
  | .join _ _ r, .right x => .right (ofRealSite r x)

def realSites (tree : MarkTree.Tree ℝ≥0) : Site tree ≃ Site (realTree tree) where
  toFun := toRealSite
  invFun := ofRealSite tree
  left_inv := by
    intro x
    induction x with
    | vertex => rfl
    | left x ih => exact congrArg Site.left ih
    | right x ih => exact congrArg Site.right ih
  right_inv := by
    induction tree with
    | vertex => intro x; cases x; rfl
    | join l w r il ir =>
      intro x
      cases x with
      | left x => exact congrArg Site.left (il x)
      | right x => exact congrArg Site.right (ir x)

def Input.tree (input : Input n m) := realTree input.weightedTree

def Input.address (input : Input n m) : Fin n ≃ Site input.tree :=
  input.site.trans (realSites input.weightedTree)

/-- Preserve the original vertex name in the actual role template. All four
copy tickets use their owner's site, while every real leaf has one handle. -/
def Input.ports (input : Input n m) : ClosedPhysicalRoot.Ports (Fin n) (Copy n) where
  root := 0
  ticketRoot := fun _ => 0
  ticket := Copy.site
  destination := fun fire => if h : fire.address < n then ⟨fire.address,h⟩ else input.source
  template := fun x => ⟨0,x.val,0,0,0,.hard,0⟩
  adjust := fun _ d => d

def Input.addressing (input : Input n m) : Addressing (Fin n) (Copy n) input.tree :=
  ⟨input.ports, fun i => some (input.address.symm i), input.address⟩

theorem Input.assigned (input : Input n m) (x : Fin n) :
    input.addressing.handle (input.addressing.address x) = some x := by
  change some (input.address.symm (input.address x)) = some x
  rw [Equiv.symm_apply_apply]

/-- The additive weight of each actual MST route is an original walk of
that exact length. -/
theorem Input.tree_walk (input : Input n m) (x y : Fin n) :
    OriginalWalk (OriginalSSSP.Graph input.edges) x y (TreeUpper.distance (input.site x) (input.site y)) := by
  let orig := input.numbered
  let chosen := input.mst
  let location := MarkedMST.location orig input.marked chosen.tree
  have physical {u v : Site input.weightedTree} {w : ℝ≥0} (edge : TreeUpper.Edge u w v) :
      ∃ i, Incident (OriginalSSSP.Graph input.edges) i (location u) w (location v) := by
    obtain ⟨⟨i, side⟩,_,sourceEq,targetEq,weight⟩ := MarkedMST.physical_edge orig input.marked chosen.valid edge
    change (input.edges.get i).weight = w at weight
    refine ⟨i,input.edges.get i,rfl,weight,?_⟩
    cases side
    · exact .inl ⟨sourceEq,targetEq⟩
    · exact .inr ⟨targetEq,sourceEq⟩
  have project {u v : Site input.weightedTree} {k : Nat} {w : ℝ≥0} (walk : TreeUpper.Route TreeUpper.Edge u v k w) :
      OriginalWalk (OriginalSSSP.Graph input.edges) (location u) (location v) w := by
    induction walk with
    | nil => exact .nil
    | cons first _ ih =>
      obtain ⟨id,edge⟩ := physical first
      simpa only [Hardening.Length.zero_add] using OriginalOutput.Walk.append (.snoc .nil edge trivial) ih
  obtain ⟨_,walk⟩ := TreeUpper.distance_attained (input.site x) (input.site y)
  have hx : location (input.site x) = x := input.site.symm_apply_apply x
  have hy : location (input.site y) = y := input.site.symm_apply_apply y
  simpa only [hx,hy] using project walk

def Input.force (input : Input n m) (x : Fin n) : ℝ≥0 :=
  TreeUpper.distance (input.site input.source) (input.site x)

def Input.horizon (input : Input n m) : ℝ≥0 := Finset.univ.sup input.force

theorem Input.force_le_horizon (input : Input n m) (x : Fin n) : input.force x ≤ input.horizon :=
  Finset.le_sup (f := input.force) (Finset.mem_univ x)

theorem Input.label_covered (input : Input n m) (x : Fin n) :
    ∃ d, OriginalSSSP.labels input.edges input.source x = some d ∧ d ≤ input.horizon := by
  obtain ⟨d,read,cost⟩ := OriginalSSSP.reachable_label (input.tree_walk input.source x)
  exact ⟨d,read,cost.trans (input.force_le_horizon x)⟩

private def Positive : MarkTree.Tree ℝ≥0 → Prop
  | .vertex _ => True
  | .join l w r => 0 < w ∧ Positive l ∧ Positive r

private theorem erase_positive (input : Input n m) (t : MSTTreeBuilder.Named n m) :
    Positive (MarkedMST.erase input.numbered input.marked t) := by
  induction t with
  | vertex => trivial
  | join l d r il ir => exact ⟨input.positive d.1,il,ir⟩

theorem Input.nonnegative (input : Input n m) : ProxyCalendar.ObservedForest.Nonnegative input.tree := by
  change ProxyCalendar.ObservedForest.Nonnegative (realTree input.weightedTree)
  generalize input.weightedTree = tree
  induction tree with
  | vertex => trivial
  | join l w r il ir => exact ⟨w.coe_nonneg,il,ir⟩

/-- The ordinary comparison/addition capacity receives one extra nominal
cell so a cap exactly at a grid boundary is covered by its closed visit. -/
def window (cap width : ℝ) (positive : 0 < width) : NativeSchedule.Window :=
  ⟨0,0,(ArchiveRoot.capacity 0 cap width positive).val + 1,⟨cap,true⟩⟩

theorem window_covers (cap width : ℝ) (positive : 0 < width) :
    cap ≤ ((window cap width positive).count - 1 : Nat) * width := by
  simpa [window] using (ArchiveRoot.capacity 0 cap width positive).property

private def makeLayout {A T : Type*} {full : MarkTree.Tree ℝ} (cap : ℝ) : (tree : MarkTree.Tree ℝ≥0) → Positive tree →
    Layout (State A T full) (realTree tree)
  | .vertex marked, _ => NativePhysicalCalendar.leaf marked
  | .join l w r, positive =>
    let hw : (0:ℝ) < w := by exact_mod_cast positive.1
    .node w hw (fun _ => some (window cap w hw)) (makeLayout cap l positive.2.1) (makeLayout cap r positive.2.2)

def Input.layout (input : Input n m) : Layout (State (Fin n) (Copy n) input.tree) input.tree :=
  makeLayout input.horizon input.weightedTree (erase_positive input input.mst.tree)

def Input.upperCut (input : Input n m) : Cut ℝ := ⟨input.horizon,true⟩

theorem Input.bounds (input : Input n m) : (lowerCut 0).Included input.upperCut := by
  intro z before
  change ¬ (0:ℝ) ≤ z at before
  exact (lt_of_not_ge before).le.trans input.horizon.coe_nonneg

def Input.sourceCopy (input : Input n m) : Copy n := LocalCopies.native input.source .inward

def Input.start (input : Input n m) : State (Fin n) (Copy n) input.tree :=
  let book := GraphForest.initial (A := Fin n) input.sourceCopy
  let seeded := {book with physical := PhysicalBusiness.put book.physical input.sourceCopy .receipt 0}
  NativePhysicalCalendar.initial seeded (fun x => input.force x) 0

def Input.rows (input : Input n m) := ExecutionBridge.rows input.edges (OriginalLocal.graph input.edges input.marked)
  (LocalAdmission.macroRow input.edges (OriginalLocal.forest input.edges input.marked)) []

def Input.run (input : Input n m) :=
  NativePhysicalCalendar.run input.addressing input.rows input.layout 0 input.upperCut input.bounds input.start

theorem Input.start_sound (input : Input n m) :
    NativePhysicalCalendar.Valid input.addressing input.rows input.source input.start := by
  apply NativePhysicalCalendar.initial_valid
  have direct := PhysicalBusiness.initial_sound (ExecutionBridge.augmented input.edges) input.source Copy.site
    input.sourceCopy rfl
  exact PhysicalBusiness.put_sound direct .receipt (.nil (source := input.source))

theorem Input.run_valid (input : Input n m) :
    NativePhysicalCalendar.Valid input.addressing input.rows input.source input.run.1 :=
  (NativePhysicalCalendar.run_spec input.addressing input.rows input.layout 0 input.upperCut input.bounds
    input.start input.source input.start_sound).1


private theorem barrier_le_peak {tree : MarkTree.Tree ℝ≥0} (x y : Site tree) :
    barrier (toRealSite x) (toRealSite y) ≤ (TreeUpper.peak x y : ℝ) := by
  induction tree with
  | vertex => cases x; cases y; exact le_refl _
  | join l w r il ir =>
    cases x <;> cases y
    · exact il _ _
    · exact (TreeUpper.peak _ _).coe_nonneg
    · rename_i sr sl
      change (w : ℝ) ≤ (max (TreeUpper.peak sr (MarkTree.root r)) (max w (TreeUpper.peak (MarkTree.root l) sl)) : ℝ≥0)
      exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _) :
        w ≤ max (TreeUpper.peak sr (MarkTree.root r)) (max w (TreeUpper.peak (MarkTree.root l) sl)))
    · exact ir _ _

/-- The actual selected MST's replacement paths bound the join barrier
of every original numbered incidence. -/
theorem Input.peak_bound (input : Input n m) {x y : Fin n} {i : Fin m} {w : ℝ≥0}
    (edge : Incident (OriginalSSSP.Graph input.edges) i x w y) :
    TreeUpper.peak (input.site x) (input.site y) ≤ w := by
  let f := MarkedMST.addresses input.numbered input.marked input.mst
  let e := input.edges.get i
  have reindexed : Kruskal.edges (MarkedMST.reindex input.numbered f) (f x) w (f y) := by
    obtain ⟨row,lookup,weight,ends⟩ := edge
    change some e = some row at lookup
    cases Option.some.inj lookup
    refine ⟨⟨f e.left,e.weight,f e.right⟩,List.mem_map.mpr ⟨i, Fintype.complete i,rfl⟩,?_,?_⟩
    · exact weight.symm
    · rcases ends with ⟨source,target⟩ | ⟨target,source⟩
      · exact .inl ⟨congrArg f source.symm,congrArg f target.symm⟩
      · exact .inr ⟨congrArg f source.symm,congrArg f target.symm⟩
  have mst := MarkedMST.interface input.numbered input.marked input.mst
    (TruncatedPrim.four (TruncatedPrim.tagged input.numbered) input.connected).witnessed
  have replacement := mst.replacement reindexed
  have toWalk {a b : NearGraph.V input.weightedTree}
      (p : Bottleneck.Path (Bottleneck.Below (NearGraph.treeEdge input.weightedTree) w) a b) :
      Relation.ReflTransGen (MarkTree.EdgeAt w) ((NearGraph.number input.weightedTree).symm a)
        ((NearGraph.number input.weightedTree).symm b) := by
    induction p with
    | nil => exact .refl
    | cons h _ ih =>
      obtain ⟨d, inc, le⟩ := h
      exact .head (NearestMarks.price_edgeAt inc le) ih
  have path := toWalk replacement
  have left (v : Fin n) : (NearGraph.number input.weightedTree).symm (f v) = input.site v := by
    change (NearGraph.number input.weightedTree).symm ((NearGraph.number input.weightedTree) (input.site v)) = input.site v
    exact (NearGraph.number input.weightedTree).symm_apply_apply _
  rw [left, left] at path
  exact (TreeUpper.peak_iff _ _ _).mpr ((MarkTree.connected_walk _ _).mpr path)

theorem Input.barrier_le_weight (input : Input n m) {x y : Fin n} {i : Fin m} {w : ℝ≥0}
    (edge : Incident (OriginalSSSP.Graph input.edges) i x w y) :
    barrier (input.address x) (input.address y) ≤ (w : ℝ) :=
  (barrier_le_peak _ _).trans (by exact_mod_cast input.peak_bound edge)

/-- Every tight compiled row in this one-root reference layout can pay its
actual per-node static barrier. Physical rows use the MST replacement
bound; administrative turns stay at one site and are free. -/
theorem Input.tight_paid (input : Input n m) {x y : Copy n} {w : ℝ≥0}
    (leg : ExecutionBridge.Tight input.edges (OriginalLocal.graph input.edges input.marked)
      (LocalAdmission.macroRow input.edges (OriginalLocal.forest input.edges input.marked)) input.source x w y) :
    input.addressing.ports.adjust x (ExecutionBridge.truth input.edges input.source x) +
      barrier (input.addressing.address (input.addressing.ports.ticket x))
        (input.addressing.address (input.addressing.ports.ticket y)) ≤
      input.addressing.ports.adjust y (ExecutionBridge.truth input.edges input.source y) := by
  obtain ⟨id, inc⟩ := ExecutionBridge.actual_internal input.edges _ _ x y w leg.1
  have physical : barrier (input.address x.site) (input.address y.site) ≤ (w : ℝ) := by
    cases id with
    | inl i => exact input.barrier_le_weight (ExecutionBridge.numbered_incidence_iff.mp inc)
    | inr i =>
      obtain ⟨rfl,eq⟩ := ExecutionBridge.turn_incidence inc
      rw [← eq]
      have same {tree : MarkTree.Tree ℝ} (v : Site tree) : barrier v v = 0 := by
        induction v with
        | vertex => rfl
        | left _ ih | right _ ih => exact ih
      rw [same]
      exact le_refl _
  have length := congrArg NNReal.toReal leg.exact
  rw [NNReal.coe_add] at length
  change (ExecutionBridge.truth input.edges input.source x : ℝ) + barrier (input.address x.site) (input.address y.site) ≤
    (ExecutionBridge.truth input.edges input.source y : ℝ)
  rw [← length]
  linarith


/-- A real site is examined at a key only in a visited tagged interval.
Window choices are checked for all states for the fixed reference layout. -/
def Visits {σ : Type*} : {tree : MarkTree.Tree ℝ} → {lo : ℝ} → {hi : Cut ℝ} →
    NativeSchedule.Plan σ tree lo hi → Site tree → ℝ → Prop
  | _, _, _, .skip _, _, _ => False
  | _, _, _, .choose _ choose, site, key => ∀ s, Visits (choose s) site key
  | _, lo, hi, .leaf _ _ _, _, key => NativeSchedule.Contains lo hi key
  | _, _, _, .cell _ left _, .left site, key => Visits left site key
  | _, _, _, .cell _ _ right, .right site, key => Visits right site key
  | _, _, _, .within _ inside _, site, key => Visits inside site key
  | _, _, _, .next early _ later, site, key => Visits early site key ∨ Visits later site key

private theorem scan_visits {σ : Type*} {tree : MarkTree.Tree ℝ} (origin width : ℝ) (hi cap : Cut ℝ)
    (build : ∀ index lo, let cell := NativeSchedule.clipped origin width index lo hi cap
      (lowerCut cell.lower).Included cell.rightCut → NativeSchedule.Plan σ tree cell.lower cell.rightCut)
    (site : Site tree) (key : ℝ)
    (buildVisit : ∀ index lo bounds, (NativeSchedule.clipped origin width index lo hi cap).Contains key →
      Visits (build index lo bounds) site key)
    (fuel index : Nat) (lo : ℝ) (bounds : (lowerCut lo).Included hi)
    (parent : NativeSchedule.Contains lo hi key) (capKept : cap.Admits key)
    (head : origin + (index : ℝ)*width ≤ key) (tail : key < origin + ((index + fuel : Nat) : ℝ)*width) :
    Visits (NativeSchedule.scanGrid origin width hi cap build fuel index lo bounds) site key := by
  classical
  induction fuel generalizing index lo with
  | zero => simp only [Nat.add_zero] at tail; exact False.elim (not_lt_of_ge head tail)
  | succ fuel ih =>
    let cell := NativeSchedule.clipped origin width index lo hi cap
    let endPoint := origin + (index : ℝ)*width + width
    by_cases near : key < endPoint
    · have active : cell.Contains key :=
        (NativeSchedule.clipped_contains origin width index lo hi cap key).mpr ⟨⟨head,near⟩,parent,capKept⟩
      have opens : cell.rightCut.Admits cell.lower := cell.rightCut.downward active.1 active.2
      rw [NativeSchedule.scanGrid]
      split
      · split
        · exact .inl (buildVisit _ _ _ active)
        · exact buildVisit _ _ _ active
      · rename_i notOpen
        exact False.elim (notOpen opens)
    · have nextBefore : endPoint ≤ key := le_of_not_gt near
      have more := (NativeSchedule.meet hi cap).downward nextBefore ((NativeSchedule.meet_iff hi cap key).mpr ⟨parent.2,capKept⟩)
      have begin : origin + ((index+1 : Nat) : ℝ)*width ≤ key := by
        simpa [endPoint, Nat.cast_add, add_mul, add_assoc] using nextBefore
      have finish : key < origin + ((index+1+fuel : Nat) : ℝ)*width := by
        simpa only [Nat.add_assoc,Nat.add_comm 1 fuel] using tail
      rw [NativeSchedule.scanGrid]
      split
      · exact .inr (ih _ _ _ ⟨nextBefore,parent.2⟩ begin finish)
      · exact ih _ _ _ parent begin finish

private theorem layout_visits {A T : Type*} {full : MarkTree.Tree ℝ} (cap : ℝ)
    (tree : MarkTree.Tree ℝ≥0) (positive : Positive tree) (site : Site (realTree tree)) {key : ℝ}
    (nonnegative : 0 ≤ key) (atMost : key ≤ cap)
    (lo : ℝ) (hi : Cut ℝ) (bounds : (lowerCut lo).Included hi) (parent : NativeSchedule.Contains lo hi key) :
    Visits (NativeSchedule.compile (makeLayout (full := full) (A := A) (T := T) cap tree positive) lo hi bounds) site key := by
  induction tree generalizing lo hi with
  | vertex m => exact parent
  | join l w r il ir =>
    let hw : (0:ℝ) < w := by exact_mod_cast positive.1
    let frame := window cap w hw
    have capKept : frame.cap.Admits key := atMost
    have start : frame.origin + (frame.first : ℝ)*w ≤ key := by simpa [frame, window] using nonnegative
    have finish : key < frame.origin + ((frame.first+frame.count : Nat) : ℝ)*w := by
      have capacity := (ArchiveRoot.capacity 0 cap w hw).property
      simp only [frame,window,Nat.cast_add,Nat.cast_one,zero_add] at ⊢ capacity
      nlinarith
    simp only [makeLayout, NativeSchedule.compile, Visits]
    intro _
    refine scan_visits frame.origin _ _ _ _ site key ?_ frame.count frame.first lo bounds parent capKept start finish
    intro i a covered inside
    cases site with
    | left x => exact il positive.2.1 x _ _ covered inside
    | right y => exact ir positive.2.2 y _ _ covered inside

/-- Every real designated vertex's force lies in a visited leaf interval of
this concrete layout, including a force exactly on the permanent cap. -/
theorem Input.force_visited (input : Input n m) (x : Fin n) :
    Visits (NativeSchedule.compile input.layout 0 input.upperCut input.bounds)
      (input.address x) (input.force x) :=
  layout_visits input.horizon input.weightedTree (erase_positive input input.mst.tree) (input.address x)
    (input.force x).coe_nonneg (by exact_mod_cast input.force_le_horizon x) 0 input.upperCut input.bounds
    ⟨(input.force x).coe_nonneg, by exact_mod_cast input.force_le_horizon x⟩


open NativePhysicalCalendar (Sample)

private structure Stable {A T : Type*} {tree : MarkTree.Tree ℝ} (first last : State A T tree) : Prop where
  keys : last.machine.key = first.machine.key
  stays : ∀ a, first.machine.finished a = true → last.machine.finished a = true
  samples : ∀ o ∈ first.samples, o ∈ last.samples
  added : ∀ a, last.machine.finished a = true → first.machine.finished a = true ∨
    ∃ o ∈ last.samples, o.handle = a ∧ o.reading.event.key = first.machine.key a

private theorem Stable.refl {A T : Type*} {tree : MarkTree.Tree ℝ} (state : State A T tree) : Stable state state :=
  ⟨rfl,fun _ h => h,fun _ h => h,fun _ h => .inl h⟩

private theorem Stable.trans {A T : Type*} {tree : MarkTree.Tree ℝ} {first middle last : State A T tree}
    (a : Stable first middle) (b : Stable middle last) : Stable first last := by
  refine ⟨b.keys.trans a.keys,fun v h => b.stays v (a.stays v h), fun o h => b.samples o (a.samples o h),?_⟩
  intro v now
  rcases b.added v now with prior | new
  · rcases a.added v prior with old | ⟨o,seen,handle⟩
    · exact .inl old
    · exact .inr ⟨o,b.samples o seen,handle⟩
  · obtain ⟨o,seen,handle,price⟩ := new
    exact .inr ⟨o,seen,handle,price.trans (congrFun a.keys v)⟩

private theorem act_static {A T V Id : Type*} [DecidableEq A] [DecidableEq T] {tree : MarkTree.Tree ℝ}
    {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V} (loc : Addressing A T tree) (rows : PhysicalBusiness.GraphRows g point)
    (quiet : rows.batches = []) (site : Site tree) (handle : A) (cuts : Site tree → Cut ℝ)
    (fire : ProxyCalendar.Fire) (state : State A T tree) (fireKey : fire.key = state.machine.key handle) :
    Stable state (NativePhysicalCalendar.act loc rows site handle cuts fire state) ∧
    (NativePhysicalCalendar.act loc rows site handle cuts fire state).machine.finished handle = true := by
  let result := ClosedPhysicalRoot.work loc.ports rows (NativePhysicalCalendar.cutsFor loc cuts) handle fire.key state.book
  have offers : result.2 = [] := by
    unfold result ClosedPhysicalRoot.work PhysicalBusiness.GraphRows.deliver
    simp [quiet]
  let updated := {state.machine with body := result.1, finished := fun a => a == handle || state.machine.finished a}
  have machine : (NativePhysicalCalendar.act loc rows site handle cuts fire state).machine = updated := by
    change result.2.foldl WindowExhaustion.update updated = updated
    rw [offers]
    rfl
  have noKeys : (NativePhysicalCalendar.act loc rows site handle cuts fire state).machine.key = state.machine.key := by
    rw [machine]
  have marked (v : A) : (NativePhysicalCalendar.act loc rows site handle cuts fire state).machine.finished v =
      (v == handle || state.machine.finished v) := by
    rw [machine]
  let record : Sample A T tree := ⟨handle,⟨ClosedPhysicalRoot.event loc.ports handle fire.key state.book.next,site,cuts⟩,
    state.book.physical,rows.passive (ClosedPhysicalRoot.gate loc.ports (NativePhysicalCalendar.cutsFor loc cuts))
      (ClosedPhysicalRoot.event loc.ports handle fire.key state.book.next) state.book.physical⟩
  refine ⟨⟨noKeys,?_,?_,?_⟩,?_⟩
  · intro v old
    rw [marked,old]
    exact Bool.or_true _
  · intro o h
    change o ∈ record :: state.samples
    exact List.mem_cons_of_mem _ h
  · intro v h
    rw [marked] at h
    by_cases same : v = handle
    · subst v
      exact .inr ⟨record,List.mem_cons_self ..,rfl,fireKey⟩
    · exact .inl (by simpa [same] using h)
  · rw [marked]
    simp

private theorem decorate_static {A T V Id : Type*} [DecidableEq A] [DecidableEq T] {full tree : MarkTree.Tree ℝ}
    {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V} (loc : Addressing A T full) (rows : PhysicalBusiness.GraphRows g point)
    (quiet : rows.batches = []) {lo : ℝ} {hi : Cut ℝ} (plan : NativeSchedule.Plan (State A T full) tree lo hi)
    (embed : Site tree → Site full) (lift : (Site tree → Cut ℝ) → Site full → Cut ℝ)
    (serial : Nat) (state : State A T full) :
    Stable state (NativeSchedule.run (NativePhysicalCalendar.decorate loc rows plan embed lift) serial state).1 := by
  classical
  induction plan generalizing serial state with
  | skip => exact Stable.refl _
  | choose _ current ih => exact ih state embed lift serial state
  | @leaf m lo hi bounds template =>
    let site := embed (.vertex m)
    cases installed : loc.handle site with
    | none => simpa [NativePhysicalCalendar.decorate, NativeSchedule.run, site, installed] using Stable.refl state
    | some handle =>
      have ready : NativePhysicalCalendar.decorate loc rows (.leaf m bounds template) embed lift =
        .leaf m bounds (NativePhysicalCalendar.leafAction loc rows site handle (lift (fun _ => hi))) := by
        have h : loc.handle (embed (.vertex m)) = some handle := installed
        simp only [NativePhysicalCalendar.decorate,h]
        rfl
      rw [ready]
      by_cases done : state.machine.finished handle = true
      · simpa [NativeSchedule.run, NativePhysicalCalendar.leafAction, done] using Stable.refl state
      · let f := ClosedPhysicalRoot.event loc.ports handle (state.machine.key handle) state.book.next
        have pending : (NativePhysicalCalendar.leafAction loc rows site handle (lift (fun _ => hi))).pending state = some f := by
          simp [NativePhysicalCalendar.leafAction, done, f]
        by_cases inside : NativeSchedule.Contains lo hi f.key
        · simp only [NativeSchedule.run, pending, ite_eq_left inside]
          exact (act_static loc rows quiet site handle (lift (fun _ => hi)) {f with serial := serial} state rfl).1
        · simpa only [NativeSchedule.run, pending, ite_eq_right inside] using Stable.refl state
  | cell cell left right il ir =>
    let a := NativeSchedule.run (NativePhysicalCalendar.decorate loc rows left (embed ∘ Site.left)
      (fun c => lift (PhysicalBusiness.leftView cell c))) serial state
    have early := il (embed ∘ Site.left) (fun c => lift (PhysicalBusiness.leftView cell c)) serial state
    have later := ir (embed ∘ Site.right) (fun c => lift (PhysicalBusiness.rightView cell c)) (serial+a.2.length) a.1
    exact early.trans later
  | within _ _ _ ih => exact ih embed lift serial state
  | next first sep last il ir =>
    let a := NativeSchedule.run (NativePhysicalCalendar.decorate loc rows first embed lift) serial state
    exact (il embed lift serial state).trans (ir embed lift (serial+a.2.length) a.1)

private theorem visits_finished {A T V Id : Type*} [DecidableEq A] [DecidableEq T] {full tree : MarkTree.Tree ℝ}
    {g : OriginalOutput.Graph V ℝ≥0 Id} {point : T → V} (loc : Addressing A T full) (rows : PhysicalBusiness.GraphRows g point)
    (quiet : rows.batches = []) {lo : ℝ} {hi : Cut ℝ} (plan : NativeSchedule.Plan (State A T full) tree lo hi)
    (embed : Site tree → Site full) (lift : (Site tree → Cut ℝ) → Site full → Cut ℝ)
    (serial : Nat) (state : State A T full) (site : Site tree) (handle : A)
    (assigned : loc.handle (embed site) = some handle) (visited : Visits plan site (state.machine.key handle)) :
    (NativeSchedule.run (NativePhysicalCalendar.decorate loc rows plan embed lift) serial state).1.machine.finished handle = true := by
  classical
  induction plan generalizing serial state with
  | skip => exact False.elim visited
  | choose _ current ih => exact ih state embed lift serial state site assigned (visited state)
  | @leaf m lo hi bounds template =>
    cases site
    have ready : NativePhysicalCalendar.decorate loc rows (.leaf m bounds template) embed lift =
        .leaf m bounds (NativePhysicalCalendar.leafAction loc rows (embed (.vertex m)) handle (lift (fun _ => hi))) := by
      simp only [NativePhysicalCalendar.decorate,assigned]
    rw [ready]
    by_cases done : state.machine.finished handle = true
    · simp [NativeSchedule.run, NativePhysicalCalendar.leafAction, done]
    · let f := ClosedPhysicalRoot.event loc.ports handle (state.machine.key handle) state.book.next
      have pending : (NativePhysicalCalendar.leafAction loc rows (embed (.vertex m)) handle (lift (fun _ => hi))).pending state = some f := by
        simp [NativePhysicalCalendar.leafAction, done, f]
      have inside : NativeSchedule.Contains lo hi f.key := visited
      simp only [NativeSchedule.run, pending, ite_eq_left inside]
      exact (act_static loc rows quiet (embed (.vertex m)) handle (lift (fun _ => hi)) {f with serial := serial} state rfl).2
  | cell cell left right il ir =>
    let e₁ := embed ∘ Site.left
    let e₂ := embed ∘ Site.right
    let l₁ := fun c => lift (PhysicalBusiness.leftView cell c)
    let l₂ := fun c => lift (PhysicalBusiness.rightView cell c)
    let a := NativeSchedule.run (NativePhysicalCalendar.decorate loc rows left e₁ l₁) serial state
    cases site with
    | left x =>
      have done := il e₁ l₁ serial state x assigned visited
      exact (decorate_static loc rows quiet right e₂ l₂ (serial+a.2.length) a.1).stays handle done
    | right y =>
      have same := (decorate_static loc rows quiet left e₁ l₁ serial state).keys
      have active : Visits right y (a.1.machine.key handle) := by rw [same]; exact visited
      exact ir e₂ l₂ (serial+a.2.length) a.1 y assigned active
  | within _ _ _ ih => exact ih embed lift serial state site assigned visited
  | next first sep last il ir =>
    let a := NativeSchedule.run (NativePhysicalCalendar.decorate loc rows first embed lift) serial state
    change Visits first site (state.machine.key handle) ∨ Visits last site (state.machine.key handle) at visited
    rcases visited with here | later
    · have done := il embed lift serial state site assigned here
      exact (decorate_static loc rows quiet last embed lift (serial+a.2.length) a.1).stays handle done
    · have same := (decorate_static loc rows quiet first embed lift serial state).keys
      have active : Visits last site (a.1.machine.key handle) := by rw [same]; exact later
      exact ir embed lift (serial+a.2.length) a.1 site assigned active

/-- All designated real handles actually fire in the reference root with
original-only passive rows. Their initial keys remain fixed to the original
MST-tree route lengths throughout the execution. -/
theorem Input.observed (input : Input n m) (x : Fin n) :
    ∃ o ∈ input.run.1.samples, o.handle = x ∧ o.reading.event.key = input.force x ∧ o.reading ∈ input.run.2 := by
  let template := NativeSchedule.compile input.layout 0 input.upperCut input.bounds
  have done : input.run.1.machine.finished x = true := visits_finished input.addressing input.rows rfl template id id
    input.start.book.next input.start (input.address x) x (input.assigned x) (input.force_visited x)
  have stable : Stable input.start input.run.1 := decorate_static input.addressing input.rows rfl template id id
    input.start.book.next input.start
  have notDone : input.start.machine.finished x ≠ true := by
    change false ≠ true
    decide
  rcases (stable.added x done).resolve_left notDone with ⟨o,seen,source,force⟩
  have agreement := (NativePhysicalCalendar.run_spec input.addressing input.rows input.layout 0 input.upperCut input.bounds
    input.start input.source input.start_sound).2.2.2.2.2
  have membership : o.reading ∈ input.run.1.samples.map Sample.reading := List.mem_map.mpr ⟨o,seen,rfl⟩
  change List.map Sample.reading input.run.1.samples = input.run.2.reverse ++ List.map Sample.reading input.start.samples at agreement
  rw [agreement] at membership
  exact ⟨o,seen,source,force,List.mem_reverse.mp ((List.mem_append.mp membership).resolve_right (by simp [Input.start,NativePhysicalCalendar.initial]))⟩

end UndirectedSSSP.NativeRootLayout

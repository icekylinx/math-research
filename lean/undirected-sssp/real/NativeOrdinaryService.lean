import NativeOrdinaryBoundaryMetric
import NativeOrdinaryAddresses
import NativeOrdinarySpanningHeader
import NativeOrdinaryMeteredJob
import NativeCappedCompiledShape
import NativeNumericReserves

/-! An ordinary atom carries its actual numbered wires, clipped tree,
inverse tape, prepared program and registered indexed writer. An exterior
cell passes its own permanent cap to the saved program. The next call uses
the returned continuation, without reconstructing a tree or its packets. -/

noncomputable section
namespace UndirectedSSSP.NativeOrdinaryService
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeColdProgram (Window Saved)
open NativeClockMachine (Frame)
open NativeColdPhysical (State)
open NativePhysicalCalendar (Sample)
open NativeOrdinaryAddresses (mark)
open NativeOrdinaryCommitLedger (Valid)
set_option quotPrecheck false
set_option maxHeartbeats 100000
set_option pp.maxSteps 2200

variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es))
  (s : Fin n) (j C : Nat) (pos : 0<C) (q : ℝ≥0) (qp : 0<q)
  (light : NativeOrdinarySpanningHeader.Spans es q)

local notation "K" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph es conn s j) (NativeSubatomZeroNames.zero es conn s j)).1
local notation "pts" => NativeSubatomPositiveRoutes.anchors es conn s j
local notation "wires" => NativeSubatomBusinessRows.wires es conn s j
local notation "graph" => OriginalSSSP.Graph es
local notation "net" => NativeOrdinaryWriters.graph graph (pts).site wires
local notation "tree" => NativeClippedDiscovery.tree es q conn s j C pos qp
local notation "all" => NativeClippedDiscovery.complete es q conn s j C pos qp
local notation "widths" => NativeClippedDiscovery.widths es q conn s j C pos qp
local notation "clock" => (tree).erase mark
local notation "names" => some ∘ (tree).name mark
local notation "slots" => NativeOrdinaryAddresses.slots tree all
local notation "size" => NativeOrdinaryAddresses.h K
local notation "address" => NativeOrdinaryAddresses.address tree all
local notation "start" => NativeSubatomBusinessRows.handle es conn s j (LocalCopies.native s .inward)
local notation "metric" => NativeOrdinaryBoundaryMetric.build es q conn s j C pos qp light
local notation "paths" => (fun a b => ((metric).road a b).leg)
local notation "quote" => (metric).amount
local notation "root" => fun _ : Fin K => (0:Nat)
local notation "port" => NativeOrdinaryWriters.ports root 0 start
local notation "location" => (⟨port,names,address⟩ : NativePhysicalCalendar.Addressing (Fin K) (Fin K) clock)
local notation "writer" => NativeOrdinaryWriters.dispatch graph (pts).site wires root 0 start

def cells := NativeNumericReserves.table quote clock names
def spare (i : Nat) := (NativePhysicalReserveTable.get (cells es conn s j C pos q qp light) i).radius
def reserve (i : Nat) : ℝ := 2*(spare es conn s j C pos q qp light i:ℝ)
local notation "radius" => spare es conn s j C pos q qp light
local notation "life" => reserve es conn s j C pos q qp light

theorem cell_fees : cells es conn s j C pos q qp light=NativePhysicalReserveTable.table paths clock names :=
  NativeNumericReserves.table_exact quote paths (fun a b => ((metric).road a b).priced.trans (congrArg ((↑) : ℝ≥0→ℝ) ((metric).priced a b))) clock names

theorem tape_size : OrderedCuts.rank.lpack clock≤2^size := by
  rw [NativeOrdinaryAddresses.size tree all]
  exact Nat.le_of_lt Nat.lt_log2_self

def compile : NativeColdBuild.Prepared net pts size clock :=
  let table := metric
  let reserveCells := NativeNumericReserves.table table.amount clock names
  let rads := fun i => (NativePhysicalReserveTable.get reserveCells i).radius
  let span := fun i => 2*(rads i:ℝ)
  let legs := fun a b => (table.road a b).leg
  let tape := (slots).names
  let packets := NativeCappedPrepared.packets start rads legs span tape clock widths
  let result := NativeColdBuild.build packets span tape clock widths
  result.get (NativeCappedPrepared.built start rads legs span tape clock widths (tape_size es conn s j C pos q qp))

local notation "code" => compile es conn s j C pos q qp light

theorem shape : Nonempty (NativeCappedShape.Shape slots (code).leaders (code).depth (code).program names) := by
  have funded (i : Nat) : 0≤life i := mul_nonneg (by norm_num) (NNReal.coe_nonneg _)
  obtain ⟨p,found,shape⟩ := NativeCappedCompiledShape.build slots start radius paths life funded clock widths
    (tape_size es conn s j C pos q qp) names (NativeOrdinaryAddresses.numbered tree all)
  have equal : code=p := by
    apply Option.some.inj
    exact (Option.some_get _).trans found
  exact equal.symm ▸ shape

/-- The input includes both the physical candidate and the clock floor
at the receiving exterior boundary. -/
structure Seed (k : Nat) where
  target : Fin k
  price : ℝ≥0
  floor : ℝ

def offer {k h : Nat} {t : MarkTree.Tree ℝ} (tape : NativeColdOffers.Handles (Fin k) h)
    (state : State (Fin k) (Fin k) t h) (z : Seed k) : State (Fin k) (Fin k) t h :=
  let old := state.store.machine.body
  let body := PhysicalBusiness.put old.physical z.target .direct z.price
  let warm := {state.store with machine := {state.store.machine with body := {old with physical := body}}}
  {state with store := NativeColdOffers.deliver tape warm ⟨z.target,(z.price:ℝ),z.floor⟩}

theorem offered {k h : Nat} {t : MarkTree.Tree ℝ} (tape : NativeColdOffers.Handles (Fin k) h)
    (state : State (Fin k) (Fin k) t h) (z : Seed k) (ok : Valid state) : Valid (offer tape state z) := by
  apply NativeOrdinaryCommitLedger.admin state (offer tape state z) rfl _ ok
  simp only [offer,NativeColdOffers.machine,WindowExhaustion.update]

def enter (lo upper : ℝ) :=
  let empty : PhysicalBusiness.Body (Fin K) := ⟨RawRetirement.emptyBank _ _,fun _ => none,fun _ => none,[]⟩
  let book : ClosedPhysicalRoot.Book (Fin K) (Fin K) := ⟨empty,0,[],[],[]⟩
  NativeColdPhysical.mount slots ((NativePhysicalCalendar.initial book (fun _ => upper) lo : NativePhysicalCalendar.State (Fin K) (Fin K) clock))

structure Resident (k h : Nat) (t : MarkTree.Tree ℝ) (M : Type) where
  state : State (Fin k) (Fin k) t h
  cache : Option M
  counts : NativeOrdinaryMeteredJob.Counts

abbrev Session := Resident K size clock (Saved (code).depth (code).program)
local notation "session" => Session es conn s j C pos q qp light

def begin (lo upper : ℝ) : session :=
  ⟨enter es conn s j C pos q qp lo upper,some (NativeColdProgram.fresh (code).depth (code).program lo),⟨0,0⟩⟩

/-- All table arguments are mounted before the exterior frame loop. -/
def advance {V I : Type} {k h m w : Nat} {t : MarkTree.Tree ℝ} (G : OriginalOutput.Graph V ℝ≥0 I)
    (point : Fin k→V) (rows : Vector (NativeSubatomBusinessRows.Wire (Fin k) m) w)
    (owner : Fin k→Nat) (active : Nat) (fallback : Fin k) (name : MarkTree.Site t→Option (Fin k))
    (locate : Fin k→MarkTree.Site t) (tape : NativeColdOffers.Handles (Fin k) h)
    (directory : NativeOrdinaryMeteredJob.Directory G point rows owner active fallback)
    {anchors : NativeClockGaps.Anchors (Fin k) V} (prepared : NativeColdBuild.Prepared (NativeOrdinaryWriters.graph G point rows) anchors h t)
    (q : ℝ≥0) (st : Resident k h t (Saved prepared.depth prepared.program)) (frame : Frame (q:ℝ)) (deposits : List (Seed k)) :
    Resident k h t (Saved prepared.depth prepared.program) :=
  let live := deposits.foldl (offer tape) st.state
  match st.cache with
  | none => ⟨live,none,st.counts⟩
  | some old =>
    let job := NativeOrdinaryMeteredJob.action G point rows owner active fallback name locate tape directory
      prepared.leaders prepared.program ⟨some (q:ℝ),.localCell frame⟩ old live
    let out := job.eval st.counts
    ⟨out.1.1,out.1.2,out.2⟩

local notation "directory" => NativeOrdinaryMeteredJob.prepare graph (pts).site wires root 0 start

def step := advance graph (pts).site wires root 0 start names address slots directory code q

def Ready (st : session) :=
  Valid st.state ∧ NativeOrdinaryMeteredJob.Balance graph (pts).site wires root 0 start address st.state.samples st.counts

theorem step_valid (st : session) (f : Frame (q:ℝ)) (seeds : List (Seed K)) (valid : Ready es conn s j C pos q qp light st) :
    Ready es conn s j C pos q qp light (step es conn s j C pos q qp light st f seeds) := by
  let live := seeds.foldl (offer slots) st.state
  have offeredAll (ls : List (Seed K)) (init : State (Fin K) (Fin K) clock size) (old : Valid init) :
      Valid (ls.foldl (offer slots) init) ∧ (ls.foldl (offer slots) init).samples=init.samples := by
    induction ls generalizing init with
    | nil => exact ⟨old,rfl⟩
    | cons a xs ih => exact ih _ (offered slots init a old)
  obtain ⟨alive,same⟩ := offeredAll seeds st.state valid.1
  have paid : NativeOrdinaryMeteredJob.Balance graph (pts).site wires root 0 start address live.samples st.counts := same.symm ▸ valid.2
  unfold step advance
  split
  · exact ⟨alive,paid⟩
  next old _ =>
    let win : Window := ⟨some (q:ℝ),.localCell f⟩
    have agreed := NativeOrdinaryMeteredJob.actual graph (pts).site wires root 0 start names address slots directory (code).leaders
      (code).program win old live st.counts paid
    refine ⟨?_,agreed.2⟩
    change Valid ((NativeOrdinaryMeteredJob.action graph (pts).site wires root 0 start names address slots directory
      (code).leaders (code).program win old live).eval st.counts).1.1
    rw [agreed.1]
    exact NativeOrdinaryCommitLedger.indexed slots (code).leaders location _ writer _ _ _ _ _ _ alive

def runRows (lo upper : ℝ) (xs : List (Frame (q:ℝ) × List (Seed K))) : session :=
  let input := wires
  let tape := slots
  let rowBank := NativeOrdinaryMeteredJob.prepare graph (pts).site input root 0 start
  let prepared := code
  let origin := begin es conn s j C pos q qp light lo upper
  xs.foldl (fun st x => advance graph (pts).site input root 0 start names address tape rowBank prepared q st x.1 x.2) origin

theorem unique (lo upper : ℝ) (xs : List (Frame (q:ℝ) × List (Seed K))) :
    Ready es conn s j C pos q qp light (runRows es conn s j C pos q qp light lo upper xs) := by
  have allSteps (st : session) (ok : Ready es conn s j C pos q qp light st) : Ready es conn s j C pos q qp light
      (xs.foldl (fun st p => step es conn s j C pos q qp light st p.1 p.2) st) := by
    induction xs generalizing st with
    | nil => exact ok
    | cons p xs ih => exact ih _ (step_valid es conn s j C pos q qp light st p.1 p.2 ok)
  exact allSteps _ ⟨⟨List.nodup_nil,fun _ h => by cases h⟩,rfl,rfl⟩

theorem writer_bounds (st : session) (ok : Ready es conn s j C pos q qp light st) :
    st.counts.rows≤2*(8*m+4*n) ∧ st.counts.tests≤8*m+4*n := by
  have data := NativeOrdinaryExecutionLedger.callbacks graph (pts).site wires root 0 start address st.state.samples ok.1.1
  have cap := NativeSubatomProgram.row_count es conn s j
  exact ⟨ok.2.2.le.trans (data.1.trans (Nat.mul_le_mul_left 2 cap)),ok.2.1.le.trans (data.2.trans cap)⟩

theorem writer_increases (first last : session)
    (old : Ready es conn s j C pos q qp light first) (next : Ready es conn s j C pos q qp light last)
    (extends_ : ∃fresh,last.state.samples=fresh++first.state.samples) :
    first.counts.rows+first.counts.tests≤last.counts.rows+last.counts.tests := by
  obtain ⟨fresh,added⟩ := extends_
  obtain ⟨a,b⟩ := old.2
  obtain ⟨c,d⟩ := next.2
  rw [added,List.map_append,List.sum_append] at c d
  omega

theorem writerRows_work (lo upper : ℝ) (xs : List (Frame (q:ℝ) × List (Seed K))) :
    let out := runRows es conn s j C pos q qp light lo upper xs
    out.counts.rows≤2*(8*m+4*n) ∧ out.counts.tests≤8*m+4*n :=
  writer_bounds es conn s j C pos q qp light _ (unique es conn s j C pos q qp light lo upper xs)

/-- A registered exterior deposit carries an attained price at its actual
physical site, measured from the original global source. -/
structure Receipt {W D : Type} (G : OriginalOutput.Graph W ℝ≥0 D) (src : W)
    (point : Fin k → W) extends Seed k where
  attained : OriginalOutput.OriginalWalk G src (point target) price

def Receipt.source {W D : Type} {G : OriginalOutput.Graph W ℝ≥0 D} {src : W}
    {point : Fin k → W} (t : Fin k) (atSource : point t=src) (floor : ℝ) : Receipt G src point :=
  ⟨⟨t,0,floor⟩,atSource ▸ OriginalOutput.Walk.nil⟩

def eraseReceipts {k : Nat} {W D : Type} {G : OriginalOutput.Graph W ℝ≥0 D} {src : W}
    {point : Fin k→W} {q : ℝ} (xs : List (Frame q × List (Receipt G src point))) : List (Frame q × List (Seed k)) :=
  xs.map (fun x => (x.1,x.2.map (fun z => z.toSeed)))

variable {W D : Type} {G : OriginalOutput.Graph W ℝ≥0 D} {src : W}
  {point : Fin (NativeBareComponents.partition (NativeSubatomZeroNames.graph es conn s j) (NativeSubatomZeroNames.zero es conn s j)).1 → W}

def run (lo upper : ℝ) (xs : List (Frame (q:ℝ) × List (Receipt G src point))) : session :=
  runRows es conn s j C pos q qp light lo upper (eraseReceipts (k:=K) (G:=G) (src:=src) (point:=point) xs)

theorem writer_work (lo upper : ℝ) (xs : List (Frame (q:ℝ) × List (Receipt G src point))) :
    let out := run es conn s j C pos q qp light (G:=G) (src:=src) (point:=point) lo upper xs
    out.counts.rows≤2*(8*m+4*n) ∧ out.counts.tests≤8*m+4*n :=
  writerRows_work es conn s j C pos q qp light lo upper _

end UndirectedSSSP.NativeOrdinaryService

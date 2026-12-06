import NativeLargeServiceCaps
import NativeOrdinaryServiceSound
import NativeLargeDiscovery

/-! Execute each ordinary-mode child on its concrete within-atom graph.
A finite gate accepts every parent rounding in the half-open octave.
Infinite gates use the actual local weight bound. The address and cache
types of each window stream depend on the stored child; there is one
persistent run and one counter per child. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeServiceLedger
open scoped NNReal BigOperators
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeLargePivots (Stage)
open NativeLargeSubatoms (state directory Node)
open NativeLargeSubatomGraph (graph connected block)
open NativeLargeServiceCaps (gate ceiling)
open NativeClockMachine (Frame)
open NativeOrdinaryService (Receipt)
open NativeClockGaps (Route)
open NativeOrdinaryMeteredJob (Counts)
set_option quotPrecheck false
set_option maxHeartbeats 60000
set_option pp.maxSteps 1800
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)
variable (out : NativeSmallBranchInput.Result (NativeAuxiliaryForest.input p pos)) (C : Nat) (positive : 0<C)
variable {r : Fin (4*n)} {t : Node n m} (stored : (state p pos out).trees.get r=some t)
local notation "edges" => graph p pos out stored
local notation "child" => (block p pos out stored)
local notation "conn_" => connected p pos out stored
local notation "start" => (⟨0,(child).positive⟩ : Fin (child).size)
local notation "current" => gate p pos out stored

structure Clock (g : NativeLargeGateGeometry.Price) (top : ℝ≥0) where
  width : ℝ≥0
  positive : 0<width
  cover : (∃a : ℝ≥0,g=(a:NativeLargeGateGeometry.Price) ∧ width≤a ∧ a<2*width) ∨
    (g=⊤ ∧ width=top) ∨ g=0

variable (clock : Clock (gate p pos out stored) (ceiling (graph p pos out stored)))

theorem span : NativeOrdinarySpanningHeader.Spans edges clock.width := by
  rcases clock.cover with ⟨a,atGate,_,below⟩|⟨_,eq⟩|zero
  · exact NativeLargeServiceCaps.finite p pos out stored clock.width a atGate below.le
  · rw [eq]
    exact NativeLargeServiceCaps.infinite p pos out stored
  · exact NativeLargeServiceCaps.finite p pos out stored clock.width 0 zero zero_le

abbrev Handles := NativeSubatomZeroNames.Cell edges conn_ start j
local notation "K" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph edges conn_ start j) (NativeSubatomZeroNames.zero edges conn_ start j)).1

def originalSite (x : Fin (child).size) : Fin n :=
  (NativeWideBlocks.decode ((child).names.get x)).site

local notation "orig" => originalSite p pos out stored
local notation "raw" => NativeLargeInternalRows.rows p pos out r
local notation "arc" => (NativeLargeSubatomGraph.originals p pos out (r:=r)).get
local notation "net" => OriginalSSSP.Graph es
local notation "cell" => NativeSubatomPositiveRoutes.anchors edges conn_ start j
local notation "location" => orig ∘ (cell).site

theorem incident (i : Fin (raw).length) {u v w} (touch : OriginalOutput.Incident (OriginalSSSP.Graph edges) i u w v) :
    ∃k, OriginalOutput.Incident net k (orig u) w (orig v) := by
  obtain ⟨g,found,cost,ends⟩ := touch
  obtain rfl := Option.some.inj found
  obtain ⟨k,_,used,weight⟩ := NativeLargeSubatomGraph.numbered p pos out stored i
  have member : arc i∈raw := List.get_mem (raw) i
  have kept := (NativeLargeInternalRows.resident p pos out stored (arc i)).mp member
  have names := NativeAtomBlock.exact (directory p pos out) (NativeLargeSubatoms.valid p pos out) r t stored
  have left := (child).lookup (NativeWideBlocks.index (arc i).tail) (names.symm ▸ kept.2.1)
  have right := (child).lookup (NativeWideBlocks.index (arc i).head) (names.symm ▸ kept.2.2)
  have read := NativeLargeSubatomGraph.get p pos out stored i
  have L : orig ((edges).get i).left=(arc i).tail.site := by
    simp only [originalSite,read,left,NativeWideBlocks.decode_index]
  have R : orig ((edges).get i).right=(arc i).head.site := by
    simp only [originalSite,read,right,NativeWideBlocks.decode_index]
  rw [←cost,weight]
  refine ⟨k,?_⟩
  rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa only [L,R] using used
  · simpa only [L,R] using used.reverse

def project {x y w} (path : Route (OriginalSSSP.Graph edges) x y w) : Route net (orig x) (orig y) w := by
  induction path with
  | point x => exact .point _
  | edge i w h =>
    obtain ⟨k,g⟩ := Classical.indefiniteDescription _ (incident p pos out stored i h)
    exact .edge k w g
  | join _ _ ih ik => exact .join ih ik
  | back _ ih => exact ih.back

def wired (i : Fin (NativeSubatomBusinessRows.wires edges conn_ start j).size) :=
  project p pos out stored (NativeSubatomBusinessRows.issued edges conn_ start j i)

structure Calls {W D : Type} (G : OriginalOutput.Graph W ℝ≥0 D) (src : W) (point : Fin k → W) (width : ℝ≥0) where
  opening : ℝ
  upper : ℝ
  windows : List (Frame (width:ℝ) × List (Receipt G src point))

def execute (calls : Calls net s location clock.width) :=
  NativeOrdinaryService.run edges conn_ start j C positive clock.width clock.positive (span p pos out stored clock)
    calls.opening calls.upper calls.windows

theorem charged (calls : Calls net s location clock.width) :
    let st := execute p pos out C positive stored clock calls
    st.counts.rows≤2*(8*(NativeLargeInternalRows.rows p pos out r).length+4*(child).size) ∧
      st.counts.tests≤8*(NativeLargeInternalRows.rows p pos out r).length+4*(child).size :=
  NativeOrdinaryService.writer_work edges conn_ start j C positive clock.width clock.positive (span p pos out stored clock)
    calls.opening calls.upper calls.windows

/-- All physical candidates in the saved child expand through its
numbered induced edges to original walks from the global source. -/
theorem attained (calls : Calls net s location clock.width) :
    PhysicalBusiness.Feasible net s location
      (execute p pos out C positive stored clock calls).state.store.machine.body.physical.direct :=
  NativeOrdinaryServiceSound.executed edges conn_ start j C positive clock.width clock.positive
    (span p pos out stored clock) (wired p pos out stored) calls.opening calls.upper calls.windows

/-- The exterior path can supply different rounded calendars and streams
at different children of the same large local instance. -/
structure Visits where
  clock : ∀r t (h : (state p pos out).trees.get r=some t),
    Clock (gate p pos out h) (ceiling (graph p pos out h))
  calls : ∀r t (h : (state p pos out).trees.get r=some t),
    let g := graph p pos out h
    let conn := connected p pos out h
    let x : Fin (block p pos out h).size := ⟨0,(block p pos out h).positive⟩
    Calls (OriginalSSSP.Graph es) s (originalSite p pos out h ∘ (NativeSubatomPositiveRoutes.anchors g conn x j).site) (clock r t h).width

def ordinaryChild (V : Visits p pos out) (r : Fin (4*n)) : Counts :=
  match found : (state p pos out).trees.get r with
  | none => ⟨0,0⟩
  | some t =>
    if NativeLocalModes.mode (block p pos out found).size j=.recursive then
      (execute p pos out C positive found (V.clock r t found) (V.calls r t found)).counts
    else ⟨0,0⟩

def directoryCounts (V : Visits p pos out) := Vector.ofFn (ordinaryChild p pos out C positive V)

theorem child_work (V : Visits p pos out) (r : Fin (4*n)) :
    let counter := (directoryCounts p pos out C positive V).get r
    let limit := 8*(NativeLargeInternalRows.rows p pos out r).length+4*((directory p pos out).data.get r).size
    counter.rows≤2*limit ∧ counter.tests≤limit := by
  rw [show (directoryCounts p pos out C positive V).get r=_ from Vector.getElem_ofFn r.isLt]
  unfold ordinaryChild
  split
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  next t found =>
    split
    · exact charged p pos out C positive found (V.clock r t found) (V.calls r t found)
    · exact ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem ordinary_work (V : Visits p pos out) :
    let table := directoryCounts p pos out C positive V
    (∑r,(table.get r).rows)≤128*m+96*n ∧ (∑r,(table.get r).tests)≤64*m+48*n := by
  let table := directoryCounts p pos out C positive V
  let M := fun r : Fin (4*n) => (NativeLargeInternalRows.rows p pos out r).length
  let N := fun r : Fin (4*n) => ((directory p pos out).data.get r).size
  have wires := (NativeLargeInternalRows.total p pos out).trans (NativeLargeShellBank.size p pos out)
  change (∑r,M r)≤8*m+4*n at wires
  have leaves : (∑r,N r)=4*n := NativeLargeSubatoms.leaves p pos out
  have max : (∑r,(8*M r+4*N r))≤64*m+48*n := by
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,leaves]
    omega
  have rows : (∑r,(table.get r).rows)≤∑r,2*(8*M r+4*N r) :=
    Finset.sum_le_sum (fun r _ => (child_work p pos out C positive V r).1)
  have tests : (∑r,(table.get r).tests)≤∑r,(8*M r+4*N r) :=
    Finset.sum_le_sum (fun r _ => (child_work p pos out C positive V r).2)
  rw [←Finset.mul_sum] at rows
  change (∑r,(table.get r).rows)≤128*m+96*n ∧ (∑r,(table.get r).tests)≤64*m+48*n
  exact ⟨by omega,tests.trans max⟩

end UndirectedSSSP.NativeLargeServiceLedger

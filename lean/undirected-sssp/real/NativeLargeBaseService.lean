import NativeLargeBaseMetric
import NativeOrdinaryServiceSound

/-! The base child mounts the capped MST, the local numbered rows, their
indexed writer and the numeral reserve table once. Re-entry consumes
the saved base program and the parent's real frame. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeBaseService
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeClockMachine (Frame)
open NativeColdProgram (Saved Window)
open NativeColdPhysical (State)
open NativeOrdinaryService (Resident Seed offer)
open NativeOrdinaryCommitLedger (Valid)
open NativeOrdinaryAddresses (mark)
variable {n m w : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n)
variable (positive : ∀i,0<(es.get i).weight) (q : ℝ≥0) (qp : 0<q)
variable (rows : Vector (NativeSubatomBusinessRows.Wire (Fin n) m) w)
set_option quotPrecheck false
set_option maxHeartbeats 1400000
local notation "G" => OriginalSSSP.Graph es
local notation "net" => NativeOrdinaryWriters.graph G id rows
local notation "points" => NativeLargeBaseMetric.anchor (n:=n)
local notation "tree" => NativeLargeBaseRoot.tree es s (q:ℝ)
local notation "complete" => NativeLargeBaseRoot.complete es s conn (q:ℝ)
local notation "widths" => NativeLargeBaseRoot.widths es s positive (q:ℝ) (by exact_mod_cast qp)
local notation "clock" => (tree).erase mark
local notation "h" => NativeOrdinaryAddresses.h n
local notation "tape" => NativeOrdinaryAddresses.slots tree complete
local notation "names" => some ∘ (tree).name mark
local notation "address" => NativeOrdinaryAddresses.address tree complete
local notation "owners" => fun _ : Fin n => (0:Nat)
local notation "where_" => (⟨NativeOrdinaryWriters.ports owners 0 s,names,address⟩ :
  NativePhysicalCalendar.Addressing (Fin n) (Fin n) clock)
local notation "writer" => NativeOrdinaryWriters.dispatch G id rows owners 0 s

def leg (a b : Fin n) : NativeClockGaps.Leg net points a b :=
  let road := NativeLargeBaseMetric.leg es conn s a b
  ⟨road.horizontal,NativeOrdinaryWriters.lift G id rows road.path,road.vertical,road.shift⟩

def spare : Nat→ℝ≥0 :=
  let metric := NativeLargeBaseMetric.prepare es conn s
  let table := NativeNumericReserves.table metric.quote clock names
  fun i => (NativePhysicalReserveTable.get table i).radius

def compile : NativeColdBuild.Prepared net points h clock :=
  let rad := spare es conn s q
  let span := fun i => 2*(rad i:ℝ)
  let table := NativeCappedPrepared.packets s rad (leg es conn s rows) span (tape).names clock widths
  let built := NativeColdBuild.build table span (tape).names clock widths
  built.get (NativeCappedPrepared.built s rad (leg es conn s rows) span (tape).names clock widths
    (by rw [NativeOrdinaryAddresses.size tree complete];exact Nat.le_of_lt Nat.lt_log2_self))

local notation "code" => compile es conn s positive q qp rows
local notation "directory_" => NativeOrdinaryMeteredJob.prepare G id rows owners 0 s

abbrev Session := Resident n h clock (Saved (code).depth (code).program)
local notation "M" => Session es conn s positive q qp rows

def openAt (lo upper : ℝ) : M :=
  let empty : PhysicalBusiness.Body (Fin n) := ⟨RawRetirement.emptyBank _ _,fun _ => none,fun _ => none,[]⟩
  let book : ClosedPhysicalRoot.Book (Fin n) (Fin n) := ⟨empty,0,[],[],[]⟩
  let raw : NativePhysicalCalendar.State (Fin n) (Fin n) clock := NativePhysicalCalendar.initial book (fun _ => upper) lo
  ⟨NativeColdPhysical.mount tape raw,some (NativeColdProgram.fresh (code).depth (code).program lo),⟨0,0⟩⟩

def step :=
  NativeOrdinaryService.advance G id rows owners 0 s names address tape directory_ code q

def Ready (st : M) : Prop :=
  Valid st.state ∧ NativeOrdinaryMeteredJob.Balance G id rows owners 0 s address st.state.samples st.counts

theorem opened (lo upper : ℝ) : Ready es conn s positive q qp rows (openAt es conn s positive q qp rows lo upper) :=
  ⟨⟨List.nodup_nil,fun _ h => by cases h⟩,rfl,rfl⟩

theorem resumed (st : M) (f : Frame (q:ℝ)) (seeds : List (Seed n)) (valid : Ready es conn s positive q qp rows st) :
    Ready es conn s positive q qp rows (step es conn s positive q qp rows st f seeds) := by
  let live := seeds.foldl (offer tape) st.state
  have offeredAll (ls : List (Seed n)) (init : State (Fin n) (Fin n) clock h) (old : Valid init) :
      Valid (ls.foldl (offer tape) init) ∧ (ls.foldl (offer tape) init).samples=init.samples := by
    induction ls generalizing init with
    | nil => exact ⟨old,rfl⟩
    | cons d ds ih => exact ih _ (NativeOrdinaryService.offered tape init d old)
  obtain ⟨alive,same⟩ := offeredAll seeds st.state valid.1
  have paid : NativeOrdinaryMeteredJob.Balance G id rows owners 0 s address live.samples st.counts := same.symm ▸ valid.2
  unfold step NativeOrdinaryService.advance
  split
  · exact ⟨alive,paid⟩
  next old _ =>
    let win : Window := ⟨some (q:ℝ),.localCell f⟩
    have agreed := NativeOrdinaryMeteredJob.actual G id rows owners 0 s names address tape directory_ (code).leaders
      (code).program win old live st.counts paid
    refine ⟨?_,agreed.2⟩
    change Valid ((NativeOrdinaryMeteredJob.action G id rows owners 0 s names address tape directory_
      (code).leaders (code).program win old live).eval st.counts).1.1
    rw [agreed.1]
    exact NativeOrdinaryCommitLedger.indexed tape (code).leaders where_ _ writer _ _ _ _ _ _ alive

end UndirectedSSSP.NativeLargeBaseService

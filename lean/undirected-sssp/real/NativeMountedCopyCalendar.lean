import NativeMountedCopyFibers
import NativeMountedTapeCoordinates

/-! Normalize the entire copy-refined physical clock against the shared
original-route prefix. Every named calendar entry retains its own unique
leaf ordinal, emitted actor, physical host, and original phase. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedCopyCalendar
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Root Forest)
open NativeWideDefining (Vertex)
open NativeMemoryGraft (Fees)
open NativeOrdinaryGraftedMetric (Tape Index points)
open NativeClockGaps (Anchors Leg)
open NativeCertificateRouter (Quote)
open MarkTree (Site)
open OrderedCuts (rank)
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}
local notation "G" => NativeSelectedPaths.graph q.numerical
local notation "P" => points q

structure Name {r : Root bank} (fees : Fees q ε) (t : Tape r) where
  rank : Fin (OrderedCuts.rank.lpack (NativeMountedCopyFibers.tree fees t))
  clock : Index t
  mark : Vertex q × Fin 4
  original : (P).site mark.1=(P).site (t.sheet.labels.get clock) ∧
    (P).offset mark.1=(P).offset (t.sheet.labels.get clock)
  deriving DecidableEq

variable {r : Root bank} {fees : Fees q ε} {t : Tape r}
def point : Anchors (Name fees t) (Fin q.addresses.size) :=
  ⟨fun a => (P).site a.mark.1,fun a => (P).offset a.mark.1⟩

def road (a b : Name fees t) : Quote G point a b :=
  let old := NativeOrdinaryGraftedMetric.road t a.clock b.clock
  let leg := old.leg
  let rebuilt : Leg G point a b := ⟨leg.horizontal,a.original.1 ▸ b.original.1 ▸ leg.path,leg.vertical,by
    show |(P).offset b.mark.1-(P).offset a.mark.1|≤_
    rw [a.original.2,b.original.2]
    exact leg.shift⟩
  ⟨old.amount,⟨rebuilt,old.priced⟩⟩

def metric (a b : Name fees t) := NativeOrdinaryGraftedMetric.metric t a.clock b.clock

theorem priced (a b : Name fees t) : (road a b).leg.cost=(metric a b:ℝ) :=
  (road a b).priced.trans (t.sheet.prices a.clock b.clock)

theorem triangle (a b c : Name fees t) : metric a c≤metric a b+metric b c :=
  NativeOrdinaryGraftedMetric.triangle t a.clock b.clock c.clock

variable (fees : Fees q ε) (f : Forest bank) (eps : 0<ε) (r : Root bank)
local notation "T" => NativeMountedExteriorInstall.install f eps r
local notation "prior" => NativeMountedCopyFibers.tree fees T
local notation "pick" => NativeMountedCopyFibers.named fees T
local notation "outer" => NativeMountedCopyFibers.outer fees T
local notation "indexOf" => NativeMountedTapeCoordinates.coordinate f eps r

private theorem occurs (x : Site prior) (v : Vertex q) (d : Fin 4) (found : pick x=some (v,d)) :
    (v,d)∈(T).bins.get ⟨rank (outer x),OrderedCuts.rank_lt _⟩ := by
  let y := outer x
  let leaf := (NativeFiberRefinement.origin (NativeOrdinaryGraftedService.mounted r)
    (NativeFiberRefinement.localTree (fun z => (NativeMountedCopyFibers.cell fees T z).marks)
      (fun z => (NativeMountedCopyFibers.cell fees T z).price)) x).2
  change (NativeMountedCopyFibers.cell fees T y).ports[rank leaf]?=some (v,d) at found
  simp only [NativeMountedCopyFibers.read,List.getElem?_toArray] at found
  exact NativeMountedCopyFibers.order_mem.mp (List.mem_of_getElem? found)

variable (actual : r.raw∈NativeBufferedForest.run q limit)

include actual in
theorem aligned (x : Site prior) (v : Vertex q) (d : Fin 4) (saved : pick x=some (v,d)) :
    let i := indexOf ⟨rank (outer x),OrderedCuts.rank_lt _⟩
    (P).site v=(P).site ((T).sheet.labels.get i) ∧ (P).offset v=(P).offset ((T).sheet.labels.get i) := by
  have member := occurs fees f eps r x v d saved
  let idx := (⟨rank (outer x),OrderedCuts.rank_lt _⟩ : Fin (OrderedCuts.rank.lpack (NativeOrdinaryGraftedService.mounted r)))
  cases eq : (T).bins.get idx with
  | nil => rw [show (T).bins.get ⟨rank (outer x),OrderedCuts.rank_lt _⟩=[] from eq] at member;contradiction
  | cons primaryName rest =>
    have hd : ((T).bins.get idx).head?=some primaryName := by rw [eq];rfl
    have first : primaryName∈(T).bins.get idx := by rw [eq];exact List.mem_cons_self
    have stamp := NativeMountedTapeCoordinates.primary f eps r idx primaryName.1 primaryName.2 hd
    have eqs := NativeMountedAliasCoordinates.atLeaf r T eps actual (outer x) v primaryName.1 d primaryName.2 member first
    dsimp only
    rwa [show (T).sheet.labels.get (indexOf ⟨rank (outer x),OrderedCuts.rank_lt _⟩)=primaryName.1 from stamp]

def tag (x : Site prior) : Option (Name fees T) :=
  match saved : pick x with
  | none => none
  | some (v,d) => some ⟨⟨rank x,OrderedCuts.rank_lt x⟩,indexOf ⟨rank (outer x),OrderedCuts.rank_lt _⟩,
    (v,d),aligned fees f eps r actual x v d saved⟩

def fallback : Name fees T :=
  ⟨⟨0,NativeClockVolume.positive prior⟩,
    0,((T).sheet.labels.get 0,0),rfl,rfl⟩

local notation "names" => tag fees f eps r actual
local notation "widths" => NativeMountedCopyFibers.widths fees T eps actual
local notation "layout" => NativeMountedCopyFibers.hierarchy fees T
local notation "calc" => (fun a b : Name fees T => metric a b)
local notation "legs" => (fun a b : Name fees T => (road a b).leg)

def tree := NativeRetimePayment.tree 2 (by decide) (NativeAdjacentRetime.metric calc prior widths names)
local notation "clock" => NativeMountedCopyCalendar.tree fees f eps r actual

theorem payment : NativeRetimePayment.Fits prior clock := NativeAdjacentPhysicalPlan.payment calc prior widths layout names

def normalize (x : Site prior) := NativeRetimePayment.forward (payment fees f eps r actual) x

theorem paid {fee : ℝ} {x y : Site prior} (holds : OrderedCuts.permits fee x y) :
    OrderedCuts.permits fee (normalize fees f eps r actual x) (normalize fees f eps r actual y) :=
  NativeRetimePayment.paid (payment fees f eps r actual) fee x y holds

theorem positive : CompleteNativeGrid.PositiveWidths clock := NativeAdjacentPhysicalPlan.widths calc prior widths layout names

theorem hierarchy : OrderedCuts.Hierarchy clock :=
  (NativeScaleClocks.geometry 2 none _
    (NativeScaleMass.safe 2 (by decide) _ (NativeAdjacentPhysicalPlan.ordered calc prior widths layout names))
    NativePhysicalRetime.flag).2.1

local notation "h" => NativeColdLeaves.width prior
local notation "slots" => NativeColdLeaves.names prior names
local notation "good" => NativeMountedCopyCalendar.positive fees f eps r actual

def compile : NativeColdBuild.Prepared G (point (fees:=fees) (t:=T)) h clock :=
  let source := fallback fees f eps r
  let data := slots
  let cells := NativeNumericReserves.table calc prior names
  let rads := fun i => (NativePhysicalReserveTable.get cells i).radius
  let ready := fun i => 2*(rads i:ℝ)
  let packet := NativeCappedPrepared.packets source rads legs ready data clock good
  let code := NativeColdBuild.build packet ready data clock good
  code.get (NativeCappedPrepared.built _ rads legs ready data clock good
    ((NativeRetimePayment.size (payment fees f eps r actual)).le.trans (Nat.le_of_lt Nat.lt_log2_self)))

theorem normalized : NativeCappedGridResidency.Normal (compile fees f eps r actual).depth (compile fees f eps r actual).program none := by
  obtain ⟨code,found,ok⟩ := NativeAdjacentPhysicalPlan.compiled calc calc triangle legs priced
    prior widths layout names (fun _ _ _ _ => rfl) h slots (fallback fees f eps r) (Nat.le_of_lt Nat.lt_log2_self)
  have agree := NativeNumericReserves.table_exact calc legs priced prior names
  have equal : code=compile fees f eps r actual := by
    unfold compile
    simp only [agree]
    exact Option.some.inj (found.symm.trans (Option.some_get _).symm)
  exact equal ▸ ok

end UndirectedSSSP.NativeMountedCopyCalendar

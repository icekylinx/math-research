import NativeOrdinaryGraftedService
import NativeMemoryPhysicalRoutes
import NativeOrdinaryBoundaryMetric
import NativeNumericReserves

/-! Register the occupied alias cohorts of the actual mounted shell by
dense leaf rank. Every adjacent name is quoted by the original spanning
tree or a cheaper last-to-first row of an installed ordinary atom. The
entire mounted shell, including exterior headers, is then normalized. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryGraftedMetric
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeWideDefining (Vertex role)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank Entry)
open NativeGraftedClocks (Zone Root)
open NativeOrdinaryGraftedService (mounted)
open NativeClockGaps (Anchors Leg)
open NativeCertificateRouter (Quote)
open NativeClippedBoundaryTape (Row)
open MarkTree (Site)
open OrderedCuts (rank)
set_option quotPrecheck false
set_option maxHeartbeats 1200000

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}
local notation "par" => NativeRadialCompiler.parameters q.addresses.size
local notation "geo" => NativeGroupedSolve.geometry q par
local notation "G" => NativeSelectedPaths.graph q.numerical

variable (q) in
def points : Anchors (Vertex q) (Fin q.addresses.size) :=
  ⟨fun v => ((NativeRoles.table geo).get (role q v).site).host,fun v => NativePlanningMetric.sigma q (role q v)⟩

local notation "P" => points q
variable (q) in
def base : ∀x y,Quote G P x y :=
  let price := NativeMemoryPhysicalRoutes.horizontal q par
  fun x y =>
    let a := price ((P).site x) ((P).site y)
    let b : ℝ≥0 := ⟨|(P).offset y-(P).offset x|,abs_nonneg _⟩
    let road : Leg G P x y := ⟨a,Classical.choice (NativeMemoryPhysicalRoutes.realized q par _ _),b,le_rfl⟩
    ⟨a+b,⟨road,by simp [road,NativeClockGaps.Leg.cost]⟩⟩

def outer (e : Entry q limit p index ε) (row : Row G (NativeAtomReserves.hosts e)) : Row G P :=
  let from_ := e.out.piece.block.names.get row.src
  let to_ := e.out.piece.block.names.get row.dst
  let old := row.road.leg
  let road : Leg G P from_ to_ := ⟨old.horizontal,old.path,old.vertical,old.shift⟩
  ⟨from_,to_,row.width,⟨row.road.amount,⟨road,row.road.priced⟩⟩⟩

def inventory (eps : 0<ε) (z : Zone bank) : List (Row G P) :=
  match z.cell with
  | none => []
  | some e =>
    if cp : 0<e.out.value then
      let stage := (NativeAtomOrdinaryWord.scale q).rank
      if NativeLocalModes.mode (NativeAtomServiceGraph.block e.out.base.cache).size stage=.recursive then
        (NativeAtomOrdinaryOffers.offers e stage 4 (by decide) cp eps).map (outer e)
      else []
    else []

def pick {M : Nat} {V I : Type} {g : OriginalOutput.Graph V ℝ≥0 I} {a : Anchors (Fin M) V}
    (fallback : ∀x y,Quote g a x y) (stored : Vector (List (Row g a)) M) (x y : Fin M) : Quote g a x y :=
  if same : x=y then (same ▸ (⟨0,⟨NativeCertificateTrace.stationary x,by simp⟩⟩ : Quote g a x x))
  else
    let root := fallback x y
    match NativeOrdinaryBoundaryMetric.select x y (stored.get x) with
    | none => root
    | some r => if root.amount≤r.amount then root else r

variable (r : Root bank)
local notation "N" => (OrderedCuts.rank.lpack (mounted r))
local notation "Port" => Vertex q × Fin 4

def destination (pair : Port × Nat) : Option (Fin N) := if ok : pair.2<N then some ⟨pair.2,ok⟩ else none

def table : Vector (List Port) N :=
  (BusinessIndex.bucketed (destination r) (NativeOrdinaryGraftedService.emit r)).map (List.map Prod.fst)

theorem contains (z : Site (NativeZeroGraft.plain r.shell)) (v : Vertex q) (d : Fin 4)
    (inside : v∈NativeGraftedNames.labels (NativeZeroGraft.item r.shell z))
    (fits : d∈(NativeOrdinaryGraftedService.field (NativeZeroGraft.item r.shell z)).digits v) :
    let site := NativeOrdinaryGraftedService.address r z v d
    (v,d)∈(table r).get ⟨rank site,OrderedCuts.rank_lt site⟩ := by
  let x := NativeOrdinaryGraftedService.address r z v d
  let i : Fin N := ⟨rank x,OrderedCuts.rank_lt x⟩
  have saved := NativeOrdinaryGraftedService.stored r z v d inside fits
  change (v,d)∈(table r).get i
  have read : (table r).get i=((BusinessIndex.bucketed (destination r) (NativeOrdinaryGraftedService.emit r)).get i).map Prod.fst := Vector.getElem_map _ i.isLt
  rw [read]
  exact List.mem_map.mpr ⟨((v,d),rank x),by
    rw [BusinessIndex.bucketed_at]
    exact List.mem_filter.mpr ⟨saved,by simp [destination,i,OrderedCuts.rank_lt]⟩,rfl⟩

def fallbackVertex (q : mask.Quotient) : Vertex q :=
  NativeWideBlocks.index (LocalCopies.native ((⟨q.source,.hard⟩ : NativeRoles.Address q.addresses.size).index) .inward)

structure Tape where
  bins : Vector (List Port) N
  emitted : bins=table r
  sheet : NativeRetimeMixedService.Sheet G P
  extent : sheet.length=N

def prepareWith (eps : 0<ε) (exterior : List (Row G P)) : Tape r :=
  let links := exterior ++ (NativeZeroGraft.groups r.shell).flatMap (inventory eps)
  let bins := table r
  let tags := bins.toList.map fun list => list.head?.map Prod.fst
  let candidates := NativeOrdinaryBoundaryMetric.buckets links
  let quote := pick (base q) candidates
  let packet := NativeRetimeMixedService.sheet (fallbackVertex q) tags quote
  ⟨bins,rfl,packet,by change tags.length=N;simp [tags]⟩

def prepare (eps : 0<ε) : Tape r := prepareWith r eps []

variable {r} (t : Tape r)
abbrev Index (t : Tape r) := Fin (t.sheet.length+1)
def anchors : Anchors (Index t) (Fin q.addresses.size) :=
  ⟨fun i => (P).site (t.sheet.labels.get i),fun i => (P).offset (t.sheet.labels.get i)⟩

def road (a b : Index t) : Quote G (anchors t) a b :=
  let q := t.sheet.roads a b
  let l := q.leg
  let rerouted : Leg G (anchors t) a b := ⟨l.horizontal,l.path,l.vertical,l.shift⟩
  ⟨q.amount,⟨rerouted,q.priced⟩⟩

def metric (a b : Index t) : ℝ≥0 := ⟨|t.sheet.times.get a-t.sheet.times.get b|,abs_nonneg _⟩

theorem priced (a b : Index t) : (road t a b).leg.cost=(metric t a b:ℝ) :=
  (road t a b).priced.trans (t.sheet.prices a b)

theorem triangle (a b c : Index t) : metric t a c≤metric t a b+metric t b c :=
  show |t.sheet.times.get a-t.sheet.times.get c|≤|t.sheet.times.get a-t.sheet.times.get b|+|t.sheet.times.get b-t.sheet.times.get c| from abs_sub_le _ _ _

def name (x : Site (mounted r)) : Option (Index t) :=
  let i : Fin N := ⟨rank x,OrderedCuts.rank_lt x⟩
  if (t.bins.get i).isEmpty then none else some ⟨i.val+1,by have := t.extent;omega⟩

variable (eps : 0<ε) (actual : r.raw∈NativeBufferedForest.run q limit)
local notation "T" => t
local notation "widths" => NativeOrdinaryGraftedService.positive r eps actual
local notation "layout" => NativeOrdinaryGraftedService.hierarchy r
local notation "num" => metric T
local notation "names" => name T
local notation "oldTree" => mounted r
local notation "legs" => (fun x y => (road T x y).leg)
local notation "metricTree" => NativeAdjacentRetime.metric num oldTree widths names

def tree := NativeRetimePayment.tree 2 (by decide) metricTree
local notation "clock" => NativeOrdinaryGraftedMetric.tree t eps actual

theorem payment : NativeRetimePayment.Fits oldTree clock :=
  NativeAdjacentPhysicalPlan.payment num oldTree widths layout names

def normalize (z : Site oldTree) : Site clock := NativeRetimePayment.forward (payment t eps actual) z

theorem paid {fee : ℝ} {x y : Site oldTree} (accepted : OrderedCuts.permits fee x y) :
    OrderedCuts.permits fee (normalize t eps actual x) (normalize t eps actual y) :=
  NativeRetimePayment.paid (payment t eps actual) fee x y accepted

theorem positive : CompleteNativeGrid.PositiveWidths clock :=
  NativeAdjacentPhysicalPlan.widths num oldTree widths layout names

local notation "h" => NativeColdLeaves.width oldTree
local notation "slots" => NativeColdLeaves.names oldTree names
local notation "radius" => NativePhysicalReserveTable.spare legs oldTree names
local notation "reserve" => NativePhysicalReserveTable.reserve legs oldTree names
local notation "built" => NativeOrdinaryGraftedMetric.positive t eps actual

def compile : NativeColdBuild.Prepared G (anchors T) h clock :=
  let tune := clock
  let data := slots
  let actualRoad := fun x y => (road t x y).leg
  let cells := NativeNumericReserves.table (metric t) oldTree (name t)
  let rads := fun i => (NativePhysicalReserveTable.get cells i).radius
  let ready := fun i => 2*(rads i:ℝ)
  let packet := NativeCappedPrepared.packets (0:Index t) rads actualRoad ready data tune built
  let code := NativeColdBuild.build packet ready data tune built
  code.get (NativeCappedPrepared.built _ rads actualRoad ready data tune built
    ((NativeRetimePayment.size (payment t eps actual)).le.trans (Nat.le_of_lt Nat.lt_log2_self)))

theorem normalized : NativeCappedGridResidency.Normal (compile t eps actual).depth (compile t eps actual).program none := by
  obtain ⟨code,found,ok⟩ := NativeAdjacentPhysicalPlan.compiled num num (triangle T) legs (priced T)
    oldTree widths layout names (fun _ _ _ _ => rfl) h slots (0:Index T) (Nat.le_of_lt Nat.lt_log2_self)
  have agree := NativeNumericReserves.table_exact num legs (priced t) oldTree names
  have equal : code=compile t eps actual := by
    unfold compile
    simp only [agree]
    exact Option.some.inj (found.symm.trans (Option.some_get _).symm)
  exact equal ▸ ok

end UndirectedSSSP.NativeOrdinaryGraftedMetric

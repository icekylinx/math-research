import NativeOrdinaryPacketService
import NativeOrdinaryDistributedTickets
import NativeClippedRowPayments

/-! Ambient original distances on the physical handles of a positive packet.
The inherited exterior cap covers even handles with no direct arrival. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryHandlePrices
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows sites horizon)
open NativeBranchDispatch (atom distance)
open NativeBranchLightGraph (input connected)
open NativeBranchAtomPrograms (start)
open NativeClockGaps (Route Leg)
open NativeOrdinaryAddresses (mark)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 700000
variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P)
local notation "geom" => NativeBranchCalendarGeometry.ofInput P
local notation "win" => (NativeBranchWindows.windows geom).get
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "last_" => horizon P r

theorem cap (x : Fin n) (listed : x∈sites P r) : (distance P x:ℝ)<(plan).cap := by
  have member := NativeBranchPieceCalendars.matched P saved listed
  have end_ := NativeBranchPieceCalendars.end_at P saved
  have component := NativeBranchPieces.compared P (congrArg Prod.fst (member.1.trans end_.1.symm))
  have order := end_.2.2 x listed
  have stops : (win x).stop≤(win last_).stop := by
    rw [NativeBranchWindows.numbered geom member.2, NativeBranchWindows.numbered geom end_.2.1] at order ⊢
    change NativeBranchTables.base geom (NativeBranchComponents.comparisonAt geom x) * 2^(NativeBranchRanks.lIndex geom x+1) ≤
      NativeBranchTables.base geom (NativeBranchComponents.comparisonAt geom last_) * 2^(NativeBranchRanks.lIndex geom last_+1)
    rw [component]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) order) zero_le
  have d := (NativeSmallBranchMetrics.brackets P (NativeBranchDispatch.exact P x)).2
  have strict := (NativeBranchWindows.brackets geom member.2).2.2.1
  change (distance P x:ℝ)<((win last_).stop:ℝ)
  exact_mod_cast (d.trans_lt (strict.trans_le stops))

theorem due (x : Fin n) (placed : x∈sites P r) :
    ∃ j, j<NativeBranchPayments.count geom last_ ∧
      (NativeOrdinaryExteriorHistory.frame P r saved j).slice.Contains (distance P x:ℝ) := by
  let d : ℝ := distance P x
  let w := (plan).width
  let j := ⌊d/w⌋₊
  have wp : 0<w := (plan).positive
  have near : (j:ℝ)*w≤d := (le_div_iff₀ wp).mp (Nat.floor_le (div_nonneg (NNReal.coe_nonneg _) wp.le))
  have after : d<(j:ℝ)*w+w := by
    have end_ := (div_lt_iff₀ wp).mp (Nat.lt_floor_add_one (d/w))
    simpa only [add_mul, one_mul] using end_
  let ticks := NativeBranchPayments.count geom last_
  have last := NativeOrdinaryExteriorHistory.endTime P r saved
  have room : (j:ℝ)*w<((ticks-1:Nat):ℝ)*w := (near.trans_lt (cap P r saved x placed)).trans_eq last.symm
  have index : (j:ℝ)<((ticks-1:Nat):ℝ) := by
    by_contra! larger
    exact room.not_ge (mul_le_mul_of_nonneg_right larger wp.le)
  have before : j<ticks-1 := by exact_mod_cast index
  refine ⟨j, before.trans_le (Nat.sub_le _ _), (NativeBranchPieceScan.contains plan _ _).mpr ?_⟩
  exact ⟨near, after, (cap P r saved x placed).le⟩

theorem posted (k : Fin (rows P).length) (x : Fin n)
    (placed : x∈sites P (NativeOrdinaryDistributedAgenda.entry P k)) :
    let p := NativeOrdinaryDistributedAgenda.entry P k
    let known := NativeOrdinaryDistributedAgenda.registered P k
    ∃ taken a tail, taken++(a,k.val)::tail=NativeOrdinaryTicketDispatch.stream P ∧
      (NativeOrdinaryExteriorHistory.frame P p known (a.val-(NativeOrdinaryDistributedAgenda.offsets P).get k)).slice.Contains
        (distance P x:ℝ) := by
  let p := NativeOrdinaryDistributedAgenda.entry P k
  let known := NativeOrdinaryDistributedAgenda.registered P k
  obtain ⟨j, fit, window⟩ := due P p known x placed
  have seen : j∈(NativeOrdinaryTicketDispatch.stream P).filterMap (NativeOrdinaryDistributedTickets.read P k) := by
    rw [NativeOrdinaryDistributedTickets.history]
    exact List.mem_range.mpr fit
  obtain ⟨⟨a,slot⟩,occurs,read⟩ := List.mem_filterMap.mp seen
  by_cases same : slot=k.val
  · subst slot
    have eq : a.val-(NativeOrdinaryDistributedAgenda.offsets P).get k=j := by
      simpa [NativeOrdinaryDistributedTickets.read] using read
    obtain ⟨taken,tail,stream⟩ := List.eq_append_cons_of_mem occurs
    exact ⟨taken,a,tail,stream.1.symm,eq.symm ▸ window⟩
  · simp [NativeOrdinaryDistributedTickets.read,same] at read

variable (i : Fin (r.2.tail.length+1))
local notation "rep" => (NativeBranchPieceChildren.anchors P r).get i
local notation "child" => atom P rep
local notation "home" => NativeBranchAtomPrograms.site P child
local notation "local_" => input P child
local notation "conn" => connected P child
local notation "src" => start P child
local notation "K" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph local_ conn src 0) (NativeSubatomZeroNames.zero local_ conn src 0)).1
local notation "pts" => NativeSubatomPositiveRoutes.anchors local_ conn src 0
local notation "point" => home ∘ (pts).site
local notation "wire" => NativeSubatomBusinessRows.wires local_ conn src 0
local notation "G" => OriginalSSSP.Graph P.edges
local notation "net" => NativeOrdinaryWriters.graph (OriginalSSSP.Graph local_) (pts).site wire
local notation "q" => NativeOrdinaryPacketService.width P r saved
local notation "span" => NativeOrdinaryPacketService.spans P r saved i
local notation "tree" => NativeClippedDiscovery.tree local_ q conn src 0 4 (by decide) (plan).positive
local notation "full" => NativeClippedDiscovery.complete local_ q conn src 0 4 (by decide) (plan).positive
local notation "address" => NativeOrdinaryAddresses.address tree full
local notation "barrier" => ProxyCalendar.ObservedForest.barrier

theorem handle (a : Fin K) : (distance P (point a):ℝ)<(plan).cap := by
  apply cap P r saved
  have inRow : rep∈r.2.sites := List.mem_iff_get.mpr ⟨i.cast (by simp [NativeBranchWidthRuns.Run.sites]),rfl⟩
  exact List.mem_flatMap.mpr ⟨rep,inRow,List.get_mem _ ((pts).site a)⟩

theorem opening (lo : ℝ) (a : Fin K) :
    (distance P (point a):ℝ) <
      (NativeOrdinaryService.begin local_ conn src 0 4 (by decide) q (plan).positive span lo (plan).cap).state.store.machine.key a :=
  handle P r saved i a

theorem receipt (z : NativeOrdinaryService.Receipt G P.source point) : distance P (point z.target) ≤ z.price :=
  (NativeBranchDispatch.exact P _).2 _ z.attained

theorem route {a b : Fin K} {fee : ℝ≥0} (edge : Route net ((pts).site a) ((pts).site b) fee) :
    distance P (point b) ≤ distance P (point a)+fee := by
  obtain ⟨localRoad⟩ := NativeOrdinaryWriters.lower (OriginalSSSP.Graph local_) (pts).site wire
    (NativeSubatomBusinessRows.issued local_ conn src 0) edge
  let road := NativeOrdinaryPacketService.project P r i localRoad
  exact (NativeBranchDispatch.exact P _).2 _ ((NativeBranchDispatch.exact P _).1.append road.walk)

theorem transport {a b : Fin K} (leg : Leg net pts a b) :
    (distance P (point b):ℝ) ≤ (distance P (point a):ℝ)+leg.cost := by
  have move : (distance P (point b):ℝ) ≤ (distance P (point a):ℝ)+(leg.horizontal:ℝ) := by
    exact_mod_cast route P r i (a:=a) (b:=b) leg.path
  unfold NativeClockGaps.Leg.cost
  linarith [NNReal.coe_nonneg leg.vertical]

theorem clockTransport {a b : Fin K} (leg : Leg net pts a b) :
    (pts).time (fun v => distance P (home v)) b ≤ (pts).time (fun v => distance P (home v)) a + leg.cost := by
  simpa only [NativeClockGaps.Anchors.time, NativeSubatomPositiveRoutes.anchors, add_zero, Function.comp_apply]
    using transport P r i leg

local notation "size" => NativeOrdinaryAddresses.h K
local notation "clock" => (tree).erase mark
local notation "slots" => NativeOrdinaryAddresses.slots tree full
local notation "state_" => NativeColdPhysical.State (Fin K) (Fin K) clock size
local notation "arrival" => NativeOrdinaryService.Receipt G P.source point
local notation "enter" => NativeOrdinaryService.offer slots
local notation "cost" => fun (a : Fin K) => (distance P (point a):ℝ)

theorem deposits (st : state_) (ds : List arrival) (old : ∀ a, cost a≤st.store.machine.key a) :
    ∀ a, cost a≤((ds.map NativeOrdinaryService.Receipt.toSeed).foldl enter st).store.machine.key a := by
  induction ds generalizing st with
  | nil => exact old
  | cons z rest ih =>
    apply ih
    intro a
    simp only [NativeOrdinaryService.offer, NativeColdOffers.machine, WindowExhaustion.update]
    split
    next eq =>
      subst a
      apply le_min (old _)
      have paid : cost z.target≤(z.price:ℝ) := by exact_mod_cast receipt P r i z
      exact paid.trans ((le_max_right _ _).trans (le_max_right _ _))
    next => exact old _

theorem quoted (st : state_) (ds : List arrival) (z : arrival) (inside : z∈ds) :
    let out := (ds.map NativeOrdinaryService.Receipt.toSeed).foldl enter st
    out.store.machine.key z.target ≤ max (st.store.machine.reached z.target) (max z.floor (z.price:ℝ)) := by
  have decreases (ys : List arrival) (state : state_) (a : Fin K) :
      ((ys.map NativeOrdinaryService.Receipt.toSeed).foldl enter state).store.machine.key a ≤ state.store.machine.key a := by
    induction ys generalizing state with
    | nil => exact le_rfl
    | cons d ys ih =>
      apply (ih _).trans
      simp only [NativeOrdinaryService.offer, NativeColdOffers.machine, WindowExhaustion.update]
      split
      · exact min_le_left _ _
      · exact le_rfl
  induction ds generalizing st with
  | nil => cases inside
  | cons d ds ih =>
    rcases List.mem_cons.mp inside with eq | hd
    · subst d
      apply (decreases ds (enter st z.toSeed) z.target).trans
      simp only [NativeOrdinaryService.offer, NativeColdOffers.machine, WindowExhaustion.update]
      exact min_le_right _ _
    · have later := ih (enter st d.toSeed) hd
      have reached : (enter st d.toSeed).store.machine.reached=st.store.machine.reached := by
        simp only [NativeOrdinaryService.offer, NativeColdOffers.machine, WindowExhaustion.update]
      rw [reached] at later
      exact later

theorem openedQuote (lo : ℝ) (ds : List arrival) (z : arrival) (inside : z∈ds)
    (exactPrice : z.price=distance P (point z.target))
    (arrived : z.floor≤cost z.target) (opened : lo≤cost z.target) :
    let st := (NativeOrdinaryService.begin local_ conn src 0 4 (by decide) q (plan).positive span lo (plan).cap).state
    let out := (ds.map NativeOrdinaryService.Receipt.toSeed).foldl enter st
    out.store.machine.key z.target=cost z.target := by
  let st := (NativeOrdinaryService.begin local_ conn src 0 4 (by decide) q (plan).positive span lo (plan).cap).state
  have low := deposits P r saved i st ds (fun a => (opening P r saved i lo a).le) z.target
  have high := quoted P r saved i st ds z inside
  apply le_antisymm (high.trans (max_le opened (max_le arrived ?_))) low
  exact_mod_cast exactPrice.le

private theorem priceOf {t : MarkTree.Tree ℝ} (x y : MarkTree.Site t) (fee : ℝ) (nonneg : 0≤fee)
    (funded : OrderedCuts.permits fee x y) : barrier x y≤fee := by
  induction t with
  | vertex => cases x;cases y;exact nonneg
  | join l w r il ir =>
    cases x <;> cases y
    · exact il _ _ funded
    · exact nonneg
    · exact funded
    · exact ir _ _ funded

theorem paid (j : Fin (NativeSubatomProgram.rows local_ conn src 0).length) :
    barrier (address ((wire).get j).tail) (address ((wire).get j).head) ≤ (((wire).get j).weight:ℝ) :=
  priceOf _ _ _ (NNReal.coe_nonneg _) (NativeClippedRowPayments.wire local_ q conn src 0 4 (by decide)
    (plan).positive span j)

end UndirectedSSSP.NativeOrdinaryHandlePrices

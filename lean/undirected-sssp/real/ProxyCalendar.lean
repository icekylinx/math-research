import PhysicalPrices
import SSSP.GraphPropagation
import RealWeights
import OrderedCuts

/-! Actual first-group callbacks, elementary LCA chronology, and a scalar
offer from a previously drained physical ticket. The input log has the native
DFS/temporal visit order; the stored key of a fired address is its minimum
over accepted live offers and its forcing offer. -/
noncomputable section
namespace UndirectedSSSP.ProxyCalendar
open UndirectedSSSP.PhysicalPrices
open UndirectedSSSP.NativeCuts (Clock Cut)

local instance realClock : Clock ℝ where
  refl := le_refl
  trans := le_trans
  total := le_total
  add_mono := fun h w => by simpa only [add_comm w] using add_le_add_right h w
  zero_add := zero_add
  add_zero := add_zero
  comm := add_comm

inductive Kind where
  | hard | firstGroup | early | late
  deriving DecidableEq, Repr

structure Fire where
  serial : Nat
  address : Nat
  root : Nat
  body : Nat
  container : Nat
  kind : Kind
  key : ℝ

structure Item where
  release : Nat
  root : Nat
  body : Nat
  container : Nat
  raw : ℝ

/-- A release in the passive phase of callback k is available to the first
group's drain in the business phase of that same k. The callback's *own*
physical bank is deliberately not part of this test. -/
def Matches (item : Item) (c : Fire) : Prop :=
  item.release ≤ c.serial ∧ c.kind = .firstGroup ∧ item.root = c.root ∧
    item.body = c.body ∧ item.container = c.container

instance (item : Item) (c : Fire) : Decidable (Matches item c) := by
  unfold Matches; infer_instance

def firstReceiver (item : Item) (events : List Fire) : Option Fire :=
  events.find? fun c => decide (Matches item c)

theorem first_receiver (item : Item) (events : List Fire) (ideal : Fire)
    (ordered : events.Pairwise (fun a b => a.serial < b.serial))
    (present : ideal ∈ events) (eligible : Matches item ideal) :
    ∃ earlier, firstReceiver item events = some earlier ∧ earlier ∈ events ∧
      Matches item earlier ∧ earlier.serial ≤ ideal.serial := by
  induction events with
  | nil => simp at present
  | cons c rest ih =>
    by_cases hit : Matches item c
    · refine ⟨c, by simp [firstReceiver,hit],List.mem_cons_self ..,hit,?_⟩
      rcases List.mem_cons.mp present with rfl | tail
      · rfl
      · exact Nat.le_of_lt ((List.pairwise_cons.mp ordered).1 ideal tail)
    · have tail : ideal ∈ rest := (List.mem_cons.mp present).resolve_left
          (fun h => hit (h ▸ eligible))
      obtain ⟨earlier,found,mem,hm,le⟩ := ih ordered.tail tail
      exact ⟨earlier,by simpa [firstReceiver,hit] using found,
             List.mem_cons_of_mem _ mem,hm,le⟩

/-- At the shared native LCA, the temporal visit number precedes the local
child rank. Same-visit nominal grids agree. Different temporal visits have
ordered disjoint actual slices and consequently ordered numeric keys. -/
structure PairFrame (c y : Fire) where
  width : ℝ
  nonnegative : 0 ≤ width
  cVisit : Nat
  yVisit : Nat
  cChild : Nat
  yChild : Nat
  distinctBranch : cChild ≠ yChild
  cNominal : ℝ
  yNominal : ℝ
  cLower : ℝ
  cUpper : Cut ℝ
  cInside : cLower ≤ c.key
  cStarts : cNominal ≤ c.key
  cEnds : cUpper.endpoint ≤ cNominal + width
  yEnds : y.key < yNominal + width
  equalNominal : cVisit = yVisit → cNominal = yNominal
  laterVisit : yVisit < cVisit → y.key ≤ c.key
  visitOrder : cVisit < yVisit → c.serial < y.serial
  childOrder : cVisit = yVisit → cChild < yChild → c.serial < y.serial

def PairFrame.barrier {c y : Fire} (p : PairFrame c y) : ℝ :=
  if p.cChild < p.yChild then 0 else p.width

def PairFrame.cut {c y : Fire} (p : PairFrame c y) : Cut ℝ :=
  if p.yChild < p.cChild then p.cUpper else ⟨p.cLower,false⟩

/-- The actual cut gives the numeric legal clamp in constant stack lookups. -/
theorem PairFrame.floor_bound {c y : Fire} (p : PairFrame c y) :
    p.cut.endpoint ≤ c.key+p.barrier := by
  by_cases earlier : p.cChild < p.yChild
  · have opposite := Nat.not_lt_of_ge (Nat.le_of_lt earlier)
    simpa [PairFrame.cut,PairFrame.barrier,earlier,opposite] using p.cInside
  · have later : p.yChild < p.cChild := by have := p.distinctBranch; omega
    simpa [PairFrame.cut,PairFrame.barrier,earlier,later] using
      (show p.cUpper.endpoint ≤ c.key+p.width by linarith [p.cEnds,p.cStarts])

/-- If the receiving address has already fired, the *ideal* current callback
bounds its key using only chronology at their actual LCA. No old clamped
offer is assigned retroactively to a completed leaf. -/
theorem PairFrame.already_fired {c y : Fire} (p : PairFrame c y) (past : y.serial ≤ c.serial) :
    y.key ≤ c.key+p.barrier := by
  by_cases later : p.yVisit < p.cVisit
  · have key := p.laterVisit later
    unfold PairFrame.barrier; split <;> linarith [p.nonnegative]
  · have equal : p.cVisit = p.yVisit := by
      have blocked : ¬ p.cVisit < p.yVisit := fun h => by have := p.visitOrder h; omega
      omega
    have notForward : ¬ p.cChild < p.yChild := fun h => by have := p.childOrder equal h; omega
    have nom := p.equalNominal equal
    simp only [PairFrame.barrier, if_neg notForward]
    linarith [p.yEnds,p.cStarts]

/-- For cuts on the real line, inclusion implies order of their numeric
endpoints, even for open/closed equality. -/
theorem endpoint_mono {a b : Cut ℝ} (h : a.Included b) : a.endpoint ≤ b.endpoint := by
  by_contra! contrary
  let m := (a.endpoint+b.endpoint)/2
  have ma : m < a.endpoint := by dsimp [m]; linarith
  have bm : b.endpoint < m := by dsimp [m]; linarith
  have ha : a.Admits m := by
    cases e : a.closed <;> simp [NativeCuts.Cut.Admits,e] <;> linarith
  have hb := h ha
  cases e : b.closed <;> simp [NativeCuts.Cut.Admits,e] at hb <;> linarith

structure Offer where
  sentAt : Nat
  destination : Nat
  targetRoot : Nat
  sourceRoot : Nat
  scalar : ℝ

/-- All same-root proposals are clamped at the target frontier. A proposal
to a later root starts that root at its own honest scalar price. -/
def emit (sender target : Fire) (scalar : ℝ) (cutAt : Fire → Cut ℝ) : Offer where
  sentAt := sender.serial
  destination := target.address
  targetRoot := target.root
  sourceRoot := sender.root
  scalar := if sender.root = target.root then max scalar (cutAt sender).endpoint else scalar

def proxyOffers (events : List Fire) (item : Item) (target : Fire) (w phase : ℝ)
    (cutAt : Fire → Cut ℝ) : List Offer :=
  (firstReceiver item events).toList.map (fun c => emit c target (item.raw+w+phase) cutAt)

def ongoing (target : Fire) (o : Offer) : Prop :=
  o.destination = target.address ∧ o.sentAt < target.serial

instance (target : Fire) (o : Offer) : Decidable (ongoing target o) := by
  unfold ongoing; infer_instance

def firedPrice (target : Fire) (forcing : ℝ) : List Offer → ℝ
  | [] => forcing
  | o :: rest => if ongoing target o then min o.scalar (firedPrice target forcing rest)
                 else firedPrice target forcing rest

theorem price_le_offer (y : Fire) (forcing : ℝ) (ledger : List Offer) {o : Offer}
    (recorded : o ∈ ledger) (live : ongoing y o) : firedPrice y forcing ledger ≤ o.scalar := by
  induction ledger with
  | nil => simp at recorded
  | cons first rest ih =>
    rcases List.mem_cons.mp recorded with same | tail
    · subst first
      simpa only [firedPrice,if_pos live] using min_le_left o.scalar (firedPrice y forcing rest)
    · by_cases h : ongoing y first
      · simpa only [firedPrice,if_pos h] using
          le_trans (min_le_right first.scalar (firedPrice y forcing rest)) (ih tail)
      · simpa only [firedPrice,if_neg h] using ih tail

/-- The first actual matching callback is sufficient in both cases: a live
receiver sees the genuine earlier clamped offer, while a receiver already
fired by the ideal callback uses the ideal LCA-order witness. -/
theorem previously_drained (events : List Fire) (item : Item) (ideal y : Fire)
    (idealEvent : ideal ∈ events) (ordered : events.Pairwise (fun a b => a.serial < b.serial))
    (matched : Matches item ideal) (sameRoot : ideal.root = y.root)
    (p : PairFrame ideal y) (cutAt : Fire → Cut ℝ)
    (atIdeal : cutAt ideal = p.cut)
    (cutOrder : ∀ c ∈ events, Matches item c → c.serial ≤ ideal.serial →
       ideal.serial < y.serial → (cutAt c).Included (cutAt ideal))
    (w phase limit forcing : ℝ) (other : List Offer)
    (honest : item.raw+w+phase ≤ limit) (paid : ideal.key+p.barrier ≤ limit)
    (actual : y.key = firedPrice y forcing (other ++ proxyOffers events item y w phase cutAt)) :
    y.key ≤ limit := by
  by_cases wasDone : y.serial ≤ ideal.serial
  · exact (p.already_fired wasDone).trans paid
  · have future : ideal.serial < y.serial := by omega
    obtain ⟨clock,first,mem,matchClock,before⟩ := first_receiver item events ideal ordered idealEvent matched
    let offer := emit clock y (item.raw+w+phase) cutAt
    have inLedger : offer ∈ other ++ proxyOffers events item y w phase cutAt := by
      simp [proxyOffers,first,offer]
    have stillLive : ongoing y offer := by
      exact ⟨rfl,lt_of_le_of_lt before future⟩
    have existsPrice := price_le_offer y forcing _ inLedger stillLive
    have condition : clock.root = y.root := matchClock.2.2.1.symm.trans (matched.2.2.1.trans sameRoot)
    have clamp := endpoint_mono (cutOrder clock mem matchClock before future)
    rw [atIdeal] at clamp
    have bound : offer.scalar ≤ limit := by
      change (if clock.root = y.root then max (item.raw+w+phase) (cutAt clock).endpoint else _) ≤ limit
      simp only [if_pos condition, max_le_iff]
      exact ⟨honest,clamp.trans (p.floor_bound.trans paid)⟩
    exact actual ▸ existsPrice.trans bound

/-- Distinct execution roots use their true root order. The first real
eligible proxy supplies the later root's own numerical price. -/
theorem later_root (events : List Fire) (item : Item) (ideal y : Fire)
    (idealEvent : ideal ∈ events) (ordered : events.Pairwise (fun a b => a.serial < b.serial))
    (matched : Matches item ideal) (forwardRoot : ideal.root < y.root)
    (rootOrder : ∀ c ∈ events, c.root < y.root → c.serial < y.serial)
    (cutAt : Fire → Cut ℝ) (w phase forcing : ℝ) (other : List Offer)
    (actual : y.key = firedPrice y forcing (other ++ proxyOffers events item y w phase cutAt)) :
    (∃ o ∈ proxyOffers events item y w phase cutAt,
       o.sourceRoot < o.targetRoot ∧ o.destination = y.address) ∧
    y.key ≤ item.raw+w+phase := by
  obtain ⟨clock,first,mem,matchedClock,before⟩ := first_receiver item events ideal ordered idealEvent matched
  have roots : clock.root < y.root := by
    have eq := matchedClock.2.2.1.symm.trans matched.2.2.1
    simpa [eq] using forwardRoot
  let offer := emit clock y (item.raw+w+phase) cutAt
  have written : offer ∈ proxyOffers events item y w phase cutAt := by simp [proxyOffers,first,offer]
  have inLedger := List.mem_append_right other written
  have live : ongoing y offer := ⟨rfl,rootOrder clock mem roots⟩
  have bounded := price_le_offer y forcing _ inLedger live
  have different := ne_of_lt roots
  exact ⟨⟨offer,written,roots,rfl⟩, actual ▸ (by simpa [offer,emit,different] using bounded)⟩

/-- Finite record of the instant a protected physical ticket first retired.
The lookup is its permanent raw bank immediately after the passive phase. -/
def registeredItem (ownerRoot body container : Nat) (read : Fire → Option ℝ) (events : List Fire) :
    Option Item := do
  let c ← events.find? (fun f => (read f).isSome)
  let raw ← read c
  pure ⟨c.serial,ownerRoot,body,container,raw⟩

theorem registration_by {root body container : Nat} (events : List Fire) (read : Fire → Option ℝ)
    {c : Fire} {d : ℝ} (ordered : events.Pairwise (fun a b => a.serial < b.serial))
    (real : c ∈ events) (now : read c = some d)
    (accurate : ∀ f ∈ events, ∀ z, read f = some z → z = d) :
    ∃ item, registeredItem root body container read events = some item ∧ item.raw = d ∧
      item.release ≤ c.serial ∧ item.root = root ∧ item.body = body ∧ item.container = container := by
  induction events with
  | nil => simp at real
  | cons first rest ih =>
    cases prior : read first with
    | none =>
      have tail : c ∈ rest := (List.mem_cons.mp real).resolve_left
        (fun eq => by subst first; simp [prior] at now)
      obtain ⟨i,hi,hs⟩ := ih ordered.tail tail (fun f hf => accurate f (List.mem_cons_of_mem _ hf))
      exact ⟨i,by simpa [registeredItem,prior] using hi,hs⟩
    | some z =>
      obtain rfl := accurate first (List.mem_cons_self ..) z prior
      refine ⟨⟨first.serial,root,body,container,z⟩,by simp [registeredItem,prior],rfl,?_,rfl,rfl,rfl⟩
      rcases List.mem_cons.mp real with rfl | later
      · rfl
      · exact ((List.pairwise_cons.mp ordered).1 c later).le

/-- Quantities independent of the unknown high/low classification. Ordinary
rows and grouped rows both produce the physical price saved at their sender. -/
structure SiteData where
  root : Nat
  body : Nat
  container : Nat
  direct : Fire → Option ℝ
  retired : Fire → Option ℝ

def Suitable (x : SiteData) (c : Fire) : Prop :=
  c.kind = .firstGroup ∧ x.root = c.root ∧ x.body = c.body ∧ x.container = c.container

inductive Supply (events : List Fire) (x : SiteData) (ideal : Fire) (z : ℝ) : Type where
  | direct (read : x.direct ideal = some z) : Supply events x ideal z
  | cached (item : Item)
      (registered : registeredItem x.root x.body x.container x.retired events = some item)
      (actual : item.raw = z) (matched : Matches item ideal) : Supply events x ideal z

def Supply.sender {events x ideal z} : Supply events x ideal z → Option Fire
  | .direct _ => some ideal
  | .cached item _ _ _ => firstReceiver item events

theorem Supply.actual_sender {events x ideal z} (source : Supply events x ideal z)
    (sorted : events.Pairwise (fun a b => a.serial < b.serial)) (seen : ideal ∈ events) :
    ∃ p ∈ events, source.sender = some p ∧ p.serial ≤ ideal.serial ∧ p.root = ideal.root := by
  cases source with
  | direct read => exact ⟨ideal,seen,rfl,le_refl _,rfl⟩
  | cached item _ _ matched =>
    obtain ⟨p,found,member,used,before⟩ := first_receiver item events ideal sorted seen matched
    exact ⟨p,member,found,before,used.2.2.1.symm.trans matched.2.2.1⟩

theorem cached_supply {events x c d}
    (sorted : events.Pairwise (fun a b : Fire => a.serial < b.serial)) (seen : c ∈ events)
    (suitable : Suitable x c) (has : x.retired c = some d)
    (accurate : ∀ f ∈ events, ∀ z, x.retired f = some z → z = d) :
    Nonempty (Supply events x c d) := by
  obtain ⟨item,found,raw,released,root,body,container⟩ :=
    registration_by (root := x.root) (body := x.body) (container := x.container)
      events x.retired sorted seen has accurate
  exact ⟨.cached item found raw
    ⟨released,suitable.1,root.trans suitable.2.1,body.trans suitable.2.2.1,
     container.trans suitable.2.2.2⟩⟩

structure Ledger where
  events : List Fire
  ordered : events.Pairwise (fun a b => a.serial < b.serial)
  offers : List Offer
  forcing : Fire → ℝ
  cutAt : Fire → Fire → Cut ℝ
  actual : ∀ y ∈ events, y.key = firedPrice y (forcing y) offers
  roots : ∀ c ∈ events, ∀ y ∈ events, c.root < y.root → c.serial < y.serial
  cuts : ∀ c ∈ events, ∀ h ∈ events, ∀ y ∈ events, c.serial ≤ h.serial → h.serial < y.serial →
    c.root = y.root → h.root = y.root → (cutAt y c).Included (cutAt y h)

/-- One genuine registered directed row. It records the scalar proposed from
the actual first drain of this *specific* physical source, including a
direct exterior raw when that is the actual supply. -/
def Sends (l : Ledger) {x c z} (source : Supply l.events x c z) (y : Fire) (value : ℝ) : Prop :=
  ∀ p, source.sender = some p → emit p y value (l.cutAt y) ∈ l.offers

/-- The two numerical effects of an actual same-root address comparison.
They can be derived either from the native temporal occurrence calculus
or directly from the two actual visits of a common LCA. -/
structure LocalMove (l : Ledger) (c y : Fire) where
  charge : ℝ
  floor : (l.cutAt y c).endpoint ≤ c.key+charge
  past : y.serial ≤ c.serial → y.key ≤ c.key+charge

def PairFrame.movement {l : Ledger} {c y : Fire} (p : PairFrame c y)
    (recorded : l.cutAt y c = p.cut) : LocalMove l c y :=
  ⟨p.barrier,by rw [recorded]; exact p.floor_bound,p.already_fired⟩

inductive Permission (l : Ledger) (c y : Fire) (limit : ℝ) : Type where
  | localRow (same : c.root = y.root) (p : PairFrame c y) (atCurrent : l.cutAt y c = p.cut)
      (paid : c.key+p.barrier ≤ limit) : Permission l c y limit
  | generated (same : c.root = y.root) (move : LocalMove l c y)
      (paid : c.key+move.charge ≤ limit) : Permission l c y limit
  | nextRoot (forward : c.root < y.root) : Permission l c y limit

theorem Ledger.timely (l : Ledger) {x c y z value limit} (source : Supply l.events x c z)
    (real : c ∈ l.events) (target : y ∈ l.events) (written : Sends l source y value)
    (honest : value ≤ limit) (allowed : Permission l c y limit) : y.key ≤ limit := by
  obtain ⟨earlier,mem,found,seq,root⟩ := source.actual_sender l.ordered real
  have sent := written earlier found
  have localRule (same : c.root = y.root) (m : LocalMove l c y) (paid : c.key+m.charge ≤ limit) :
      y.key ≤ limit := by
    by_cases past : y.serial ≤ c.serial
    · exact (m.past past).trans paid
    · have future : c.serial < y.serial := by omega
      have live : ongoing y (emit earlier y value (l.cutAt y)) := ⟨rfl,lt_of_le_of_lt seq future⟩
      have cap := price_le_offer y (l.forcing y) l.offers sent live
      have shared := root.trans same
      have floor := endpoint_mono (l.cuts earlier mem c real y target seq future shared same)
      rw [l.actual y target]
      apply cap.trans
      simpa [emit,shared,max_le_iff] using And.intro honest (floor.trans (m.floor.trans paid))
  cases allowed with
  | nextRoot forward =>
    have below : earlier.root < y.root := root ▸ forward
    have live : ongoing y (emit earlier y value (l.cutAt y)) :=
      ⟨rfl,l.roots earlier mem y target below⟩
    have p := price_le_offer y (l.forcing y) l.offers sent live
    rw [l.actual y target]
    simpa only [emit,if_neg (ne_of_lt below)] using p.trans
      (show (emit earlier y value (l.cutAt y)).scalar ≤ limit by simp [emit,ne_of_lt below,honest])
  | localRow same p atCurrent paid =>
    let m := p.movement atCurrent
    exact localRule same m paid
  | generated same m paid => exact localRule same m paid

/-- Scalar inputs to the physical proofs. The two memory variables are the
passive forward memory and active backward memory of the registered fibers. -/
structure Prices where
  d : ℝ
  host : ℝ
  r : ℝ
  beta : ℝ
  a : ℝ
  b : ℝ
  pm : ℝ
  am : ℝ
  positive : 0 < r
  smallBeta : beta ≤ 2*r/1048576
  smallA : a ≤ beta
  smallB : b ≤ 16*r/1048576

def Prices.R (v : Prices) := passive v.d v.r v.a v.pm

def Prices.U (v : Prices) := active v.d v.r v.b v.am

def Prices.scalar (v : Prices) := v.d+v.r-v.b

theorem Prices.scalar_le (v : Prices) : v.scalar ≤ v.U := by
  unfold Prices.scalar Prices.U active
  linarith [debt_nonneg v.am v.r]

structure High (l : Ledger) where
  price : Prices
  banks : SiteData
  J : Fire
  present : J ∈ l.events
  front : Suitable banks J
  high : price.d+price.r/64 < price.host
  baseline : price.host-price.b ≤ J.key
/-- Only an interior *target* needs a protected receipt at its sentinel base.
The first exterior high is allowed to use its own direct J even when the
selected I receipt is at a different old address. -/
structure HighReceipt {l : Ledger} (v : High l) where
  gap : Fire → ℝ
  ownGap : gap v.J ≤ 2*v.price.r/65536
  accurate : ∀ c ∈ l.events, ∀ z, v.banks.retired c = some z → z = v.price.d
  rawDeadline : ∀ c ∈ l.events, c.root = v.banks.root →
    v.price.R+gap c ≤ c.key → v.banks.retired c = some v.price.d

/-- The following local conclusion uses the numeric deadline that the
tagged physical bank has proved. In particular it also establishes readiness
if the current ideal callback is the site's own actual sentinel. -/
theorem HighReceipt.own_read {l : Ledger} {v : High l} (receipt : HighReceipt v) : v.banks.retired v.J = some v.price.d := by
  have h := (high_gate v.price.positive v.high v.price.smallBeta v.price.smallA v.price.smallB
    (m := v.price.pm)).1
  apply receipt.rawDeadline v.J v.present v.front.2.1.symm
  unfold Prices.R
  linarith [receipt.ownGap,v.baseline]

/-- State along a true high suffix. Its actual observer can be a different
physical site in the same active container. The supply itself specifies a
real direct raw or a particular item computed from the finite retirement log. -/
structure Served {l : Ledger} (v : High l) where
  clock : Fire
  actual : clock ∈ l.events
  front : Suitable v.banks clock
  due : clock.key ≤ v.price.U
  source : Supply l.events v.banks clock v.price.d

theorem High.served_at_sentinel {l : Ledger} (v : High l) (receipt : HighReceipt v) (timely : v.J.key ≤ v.price.U) :
    Nonempty (Served v) := by
  obtain ⟨supply⟩ := cached_supply l.ordered v.present v.front receipt.own_read receipt.accurate
  exact ⟨⟨v.J,v.present,v.front,timely,supply⟩⟩

/-- First high after an exterior edge can use its separately written direct
bank even if its geographically different exterior I ticket is still live. -/
theorem High.direct_start {l : Ledger} (v : High l) (physical : v.banks.direct v.J = some v.price.d)
    (timely : v.J.key ≤ v.price.U) : Nonempty (Served v) :=
  ⟨⟨v.J,v.present,v.front,timely,.direct physical⟩⟩

/-- Sufficient facts from the actual placement of one high-to-high row.
The shared branch grants a small geometric container and its actual LCA.
The separate branch directly records the paid native move or a later root. -/
inductive Placement {l : Ledger} {x y : High l} (atX : Served x) (receipt : HighReceipt y) : Type where
  | shared (same : Suitable y.banks atX.clock) (gain : x.price.U ≤ y.price.U)
      (pair : atX.clock ≠ y.J → LocalMove l atX.clock y.J)
      (nearby : ∀ ne, receipt.gap atX.clock+(pair ne).charge ≤ 4*y.price.r/65536) :
      Placement atX receipt
  | separate (paid : Permission l atX.clock y.J y.price.U) : Placement atX receipt

/-- A single tight positive physical row advances the analytical path
index. If its receipt is already ready, keep the original real observer.
If it is unready, pay for the next real sentinel, whose own high read is exact. -/
theorem high_step {l : Ledger} {x y : High l} (atX : Served x) (receipt : HighReceipt y) (w : ℝ)
    (tight : x.price.d+w = y.price.d)
    (send : Sends l atX.source y.J (x.price.d+w+y.price.r-y.price.b))
    (geometry : Placement atX receipt) : Nonempty (Served y) := by
  have realSend : Sends l atX.source y.J y.price.scalar := by
    simpa only [tight,Prices.scalar] using send
  cases geometry with
  | separate paid =>
    exact y.served_at_sentinel receipt (l.timely atX.source atX.actual y.present realSend y.price.scalar_le paid)
  | shared shared gain pair nearby =>
    by_cases ready : y.banks.retired atX.clock = some y.price.d
    · obtain ⟨supply⟩ := cached_supply l.ordered atX.actual shared ready receipt.accurate
      exact ⟨⟨atX.clock,atX.actual,shared,atX.due.trans gain,supply⟩⟩
    · have ne : atX.clock ≠ y.J := fun eq => ready (eq ▸ receipt.own_read)
      have oldDeadline : atX.clock.key < y.price.R+receipt.gap atX.clock :=
        lt_of_not_ge (fun due => ready (receipt.rawDeadline atX.clock atX.actual shared.2.1.symm due))
      have afford := same_container y.price.positive y.price.smallA y.price.smallBeta y.price.smallB
        (nearby ne) oldDeadline
      have common : atX.clock.root = y.J.root := shared.2.1.symm.trans y.front.2.1
      have allowed : Permission l atX.clock y.J y.price.U :=
        .generated common (pair ne) (afford.le.trans y.price.scalar_le)
      exact y.served_at_sentinel receipt (l.timely atX.source atX.actual y.present realSend y.price.scalar_le allowed)

/-- Row registrations and geometric alternatives are provided for the actual
source type and fiber, not for a new fictitious observer. -/
structure HighEdge {l : Ledger} (x y : High l) where
  receipt : HighReceipt y
  weight : ℝ
  tight : x.price.d + weight = y.price.d
  registered : ∀ a : Served x, Sends l a.source y.J (x.price.d+weight+y.price.r-y.price.b)
  placement : ∀ a : Served x, Placement a receipt

inductive HighWord {l : Ledger} (start : High l) : High l → Type where
  | nil : HighWord start start
  | snoc {u v} (before : HighWord start u) (edge : HighEdge u v) : HighWord start v

theorem follow_high_word {l : Ledger} {start finish : High l} (word : HighWord start finish)
    (initial : Nonempty (Served start)) : Nonempty (Served finish) := by
  induction word with
  | nil => exact initial
  | snoc _ edge ih =>
    obtain ⟨a⟩ := ih
    exact high_step a edge.receipt edge.weight edge.tight (edge.registered a) (edge.placement a)

/-- Closing an active word at a real terminal allows its previously used
proxy. Its own physical receipt and its actual scalar baseline remain separate. -/
theorem high_terminal {l : Ledger} {x : High l} (atX : Served x) (target : Fire)
    (real : target ∈ l.events) (candidate limit : ℝ) (safe : candidate ≤ limit)
    (send : Sends l atX.source target candidate) (permission : Permission l atX.clock target limit)
    (r threshold : ℝ) (terminalRead : Option ℝ)
    (baseline : threshold ≤ target.key) (capture : threshold ≤ target.key → terminalRead = some r) :
    target.key ≤ limit ∧ terminalRead = some r :=
  ⟨l.timely atX.source atX.actual real send safe permission,capture baseline⟩

/-- An ordinary reset with its paid backward barrier discharges the
separate-container price inequality in the high-word theorem. -/
theorem reset_paid (x y : Prices) (w mu : ℝ)
    (tight : x.d+w = y.d) (env : EnvelopePair x.r y.r x.b y.b)
    (lip : y.r ≤ x.r+w) (back : x.r ≤ y.r+w)
    (native : x.am ≤ x.r) (lowBand : 2*x.r ≤ y.am) (barrier : mu ≤ y.am/16) :
    x.U+mu ≤ y.U := by
  have h := active_reset (d := x.d) env lip back native lowBand
  rw [tight] at h
  unfold Prices.U
  linarith

theorem unchanged_memory_paid (x y : Prices) (w : ℝ)
    (tight : x.d+w = y.d) (env : EnvelopePair x.r y.r x.b y.b)
    (lip : y.r ≤ x.r+w) (back : x.r ≤ y.r+w) (mem : x.am = y.am) : x.U ≤ y.U := by
  have h := (active_same (d := x.d) (m := x.am) env lip back).1
  rw [tight] at h
  unfold Prices.U
  rw [← mem]
  linarith

/-- A real hard host's scalar writes no physical data at a low H. The
independent receipt on H's own base supplies that data when this actual gate fires. -/
theorem low_gate {l : Ledger} (x : Prices) (host target : Fire) (sender : SiteData)
    (hard : host ∈ l.events) (real : target ∈ l.events) (hardRaw : sender.direct host = some x.host)
    (low : x.host ≤ x.d+x.r/64) (reverseArm : x.d ≤ x.host+x.r) (betaNonneg : 0 ≤ x.beta)
    (send : Sends l (Supply.direct (events := l.events) hardRaw) target (x.host+16*x.beta))
    (permission : Permission l host target (x.host+16*x.beta))
    (baseline : x.host+16*x.beta ≤ target.key) (ownRaw : Option ℝ)
    (capture : x.R ≤ target.key → ownRaw = some x.d) :
    target.key ≤ x.d+2*x.r/64 ∧ ownRaw = some x.d := by
  have localBound := low_wake (m := x.pm) low reverseArm betaNonneg x.smallA x.smallBeta
  have actual := l.timely (.direct hardRaw) hard real send (le_refl _) permission
  exact ⟨actual.trans localBound.1,capture (localBound.2.trans baseline)⟩

/-- Two synchronized finite lists, one recording strict time and the other
an event relation, give the latter relation at any ordered pair of actual
callbacks. Identical serials identify the same event. -/
theorem time_relation {rel : Fire → Fire → Prop} (xs : List Fire)
    (order : xs.Pairwise (fun a b => a.serial < b.serial)) (rules : xs.Pairwise rel)
    (refl : ∀ f, rel f f) {p q : Fire} (pp : p ∈ xs) (qq : q ∈ xs)
    (before : p.serial ≤ q.serial) : rel p q := by
  induction xs with
  | nil => simp at pp
  | cons x tail ih =>
    rcases List.mem_cons.mp pp with rfl | pt
    · rcases List.mem_cons.mp qq with rfl | qt
      · exact refl _
      · exact (List.pairwise_cons.mp rules).1 _ qt
    · rcases List.mem_cons.mp qq with rfl | qt
      · have h := (List.pairwise_cons.mp order).1 _ pt
        omega
      · exact ih order.tail rules.tail pt qt

/-- For one passive ticket, the local cuts are obtained from the native
ordered visit grammar. Observers in distinct roots use their true order. -/
structure Ticket (l : Ledger) where
  root : Nat
  cut : Fire → Cut ℝ
  lower : Cut ℝ
  upper : Cut ℝ
  visits : NativeCuts.Occurrences lower upper
    ((l.events.filter (fun c => c.root == root)).map cut)

def Ticket.Admits {l : Ledger} (i : Ticket l) (c : Fire) (z : ℝ) : Prop :=
  i.root < c.root ∨ (i.root = c.root ∧ (i.cut c).Admits z)

theorem Ticket.ordered {l : Ledger} (i : Ticket l) {c p : Fire}
    (cActual : c ∈ l.events) (pActual : p ∈ l.events)
    (cLocal : c.root = i.root) (pLocal : p.root = i.root) (before : c.serial ≤ p.serial) :
    (i.cut c).Included (i.cut p) := by
  let region := l.events.filter (fun f => f.root == i.root)
  have timeOrder : region.Pairwise (fun a b => a.serial < b.serial) :=
    l.ordered.sublist (List.filter_sublist ..)
  have cuts : region.Pairwise (fun a b => (i.cut a).Included (i.cut b)) := by
    simpa only [region,List.pairwise_map] using i.visits.chronological
  have cp : c ∈ region := by simp [region,cLocal,cActual]
  have pp : p ∈ region := by simp [region,pLocal,pActual]
  exact time_relation region timeOrder cuts (fun c => (i.cut c).inc_refl) cp pp before

theorem Ticket.downward {l : Ledger} (i : Ticket l) (c : Fire) {z v : ℝ} (h : z ≤ v) :
    i.Admits c v → i.Admits c z := by
  rintro (early | ⟨same,localCut⟩)
  · exact .inl early
  · exact .inr ⟨same,(i.cut c).downward h localCut⟩

/-- A true exterior writer is an *actual* event. Its registered receiver can
be in a later root, or the writer has the stated physical budget and native
LCA slice at this passive ticket. The native exterior reset has zero debt. -/
inductive WriterPlace {l : Ledger} (i : Ticket l) (p : Fire) (x : Prices) : Type where
  | previous (old : p.root < i.root) : WriterPlace i p x
  | localRow (same : p.root = i.root) (j : NativeCuts.Slice ℝ) (earlier : Bool)
      (inside : j.Contains p.key) (here : i.cut p = j.admission earlier)
      (budget : ℝ) (positive : 0 < budget) (own : budget ≤ x.a) (native : x.pm ≤ x.r)
      (paid : p.key+(if earlier then j.width else 0) ≤ x.d-x.r+budget/8) : WriterPlace i p x

/-- A true exterior row predates every observation at which its native
target can be admitted. No equality tie among different visits can bring
an exterior raw backwards across a callback. -/
theorem exterior_before {l : Ledger} {i : Ticket l} {p c : Fire} {x : Prices}
    (real : p ∈ l.events) (now : c ∈ l.events) (whereFrom : WriterPlace i p x)
    (due : i.Admits c x.R) : p.serial < c.serial := by
  cases whereFrom with
  | previous old =>
    rcases due with early | ⟨same,_⟩
    · exact l.roots p real c now (old.trans early)
    · exact l.roots p real c now (old.trans_eq same)
  | localRow same j earlier inside here budget positive own native paid =>
    rcases due with early | ⟨atRoot,allowed⟩
    · exact l.roots p real c now (same.trans_lt early)
    · have strict : p.key+(if earlier then j.width else 0) < x.R :=
        external_entry positive own native paid
      have excluded := NativeCuts.writer_excluded j inside earlier
      by_contra! reverse
      have ordered := i.ordered now real atRoot.symm same reverse
      rw [here] at ordered
      exact excluded (ordered ((i.cut c).downward strict.le allowed))

open scoped NNReal

/-- Actual exterior physical writes, stamped with the callback whose
business rows emitted them. An initialization is visible in the first cut. -/
structure Stamped (T : Type*) where
  after : Option Nat
  ticket : T
  raw : ℝ≥0

def Stamped.arrived {T : Type*} (w : Stamped T) (c : Fire) : Bool :=
  match w.after with
  | none => true
  | some serial => decide (serial < c.serial)

def Stamped.row {T : Type*} (w : Stamped T) := (w.ticket,w.raw)

/-- Physical rows are delivered once, at the earliest later observation in
this ledger. The subsequent closure can also create work at its own event. -/
def stampedStream {T : Type*} (admit : Fire → T → ℝ≥0 → Bool) :
    List Fire → List (Stamped T) → List (RawRetirement.Event T ℝ≥0)
  | [], _ => []
  | c :: tail, pending =>
    ⟨(pending.filter (fun w => w.arrived c)).map Stamped.row,admit c⟩ ::
      stampedStream admit tail (pending.filter (fun w => !(w.arrived c)))

def nativeGate {T : Type*} {l : Ledger} (fiber : T → Ticket l)
    (adjust : T → ℝ≥0 → ℝ) (c : Fire) (i : T) (z : ℝ≥0) : Bool := by
  classical
  exact decide ((fiber i).Admits c (adjust i z))

theorem nativeGate_iff {T : Type*} {l : Ledger} (fiber : T → Ticket l)
    (adjust : T → ℝ≥0 → ℝ) (c : Fire) (i : T) (z : ℝ≥0) :
    nativeGate fiber adjust c i z = true ↔ (fiber i).Admits c (adjust i z) := by
  classical
  simp [nativeGate]

/-- Each path entry is either a real initializer or an actual protected
writer with the exact original raw and its purchased native LCA clearance. -/
inductive Entry {T : Type*} (l : Ledger) (fiber : T → Ticket l)
    (truth : T → ℝ≥0) (adjust : T → ℝ≥0 → ℝ) (issued : List (Stamped T)) (i : T) : Type where
  | initial (recorded : (⟨none,i,truth i⟩ : Stamped T) ∈ issued) :
    Entry l fiber truth adjust issued i
  | exterior (p : Fire) (real : p ∈ l.events) (x : Prices)
      (corresponds : adjust i (truth i) = x.R) (place : WriterPlace (fiber i) p x)
      (recorded : (⟨some p.serial,i,truth i⟩ : Stamped T) ∈ issued) :
    Entry l fiber truth adjust issued i

theorem Entry.arrived {T : Type*} {l : Ledger} {fiber : T → Ticket l}
    {truth : T → ℝ≥0} {adjust : T → ℝ≥0 → ℝ} {issued : List (Stamped T)} {i : T}
    (path : Entry l fiber truth adjust issued i) {c : Fire} (real : c ∈ l.events)
    (due : (fiber i).Admits c (adjust i (truth i))) :
    ∃ w ∈ issued, w.row = (i,truth i) ∧ w.arrived c = true := by
  cases path with
  | initial recorded => exact ⟨_,recorded,rfl,rfl⟩
  | exterior p hp x eq place recorded =>
    have before := exterior_before hp real place (eq ▸ due)
    exact ⟨_,recorded,rfl,by simp [Stamped.arrived,before]⟩

/-- Real physical legs use the tagged enclosure, outside-subtree, or
ordered-child cases at the same root. For distinct roots, a protected edge
runs forwards. This checks downward closure of path membership at each
actual observation without assuming the relative event serials of the
physical endpoints of the leg. -/
inductive PassiveLeg {l : Ledger} (x y : Ticket l) (R S : ℝ) : Type where
  | earlier (root : x.root < y.root) : PassiveLeg x y R S
  | localRow (same : x.root = y.root)
      (atObservation : ∀ c ∈ l.events, c.root = x.root →
        NativeCuts.LegView (x.cut c) (y.cut c) R S) : PassiveLeg x y R S

theorem PassiveLeg.precedes {l : Ledger} {x y : Ticket l} {R S : ℝ}
    (leg : PassiveLeg x y R S) {c : Fire} (real : c ∈ l.events) :
    y.Admits c S → x.Admits c R := by
  cases leg with
  | earlier root =>
    rintro (earlier | ⟨same,_⟩)
    · exact .inl (root.trans earlier)
    · exact .inl (root.trans_eq same)
  | localRow same rule =>
    rintro (earlier | ⟨atRoot,due⟩)
    · exact .inl (same.trans_lt earlier)
    · have xRoot := same.trans atRoot
      exact .inr ⟨xRoot,NativeCuts.predecessor_admission (rule c real xRoot.symm) due⟩

/-- The concrete one-delivery per stamped row, plus priced original path
entries, implies the exact chronological seed premise of the raw executor. -/
theorem stamped_valid {T : Type*} {l : Ledger} (fiber : T → Ticket l)
    (seed : T → Prop) (leg : T → ℝ≥0 → T → Prop) (truth : T → ℝ≥0) (adjust : T → ℝ≥0 → ℝ)
    (issued : List (Stamped T)) (honest : ∀ w ∈ issued, truth w.ticket ≤ w.raw)
    (entry : ∀ i, seed i → Nonempty (Entry l fiber truth adjust issued i))
    (edges : ∀ {x w y}, leg x w y → Nonempty
      (PassiveLeg (fiber x) (fiber y) (adjust x (truth x)) (adjust y (truth y))))
    (mono : ∀ i {a z}, a ≤ z → adjust i a ≤ adjust i z)
    (observations : List Fire) (sub : ∀ f ∈ observations, f ∈ l.events)
    (pending : List (Stamped T)) (history : List (T × ℝ≥0))
    (legit : ∀ w ∈ pending, w ∈ issued)
    (accounted : ∀ w ∈ issued, w ∈ pending ∨ w.row ∈ history) :
    RawRetirement.ValidStream seed leg truth history
      (stampedStream (nativeGate fiber adjust) observations pending) := by
  induction observations generalizing pending history with
  | nil => trivial
  | cons c rest ih =>
    have actual := sub c (List.mem_cons_self ..)
    let delivered := (pending.filter (fun w => w.arrived c)).map Stamped.row
    let leftover := pending.filter (fun w => !(w.arrived c))
    have packed {w : Stamped T} (p : w ∈ pending) (seen : w.arrived c = true) :
        w.row ∈ delivered := List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨p,seen⟩,rfl⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i z member
      change (i,z) ∈ delivered at member
      obtain ⟨w,hw,same⟩ := List.mem_map.mp member
      have h := honest w (legit w (List.mem_filter.mp hw).1)
      have bound : truth w.row.1 ≤ w.row.2 := h
      rw [same] at bound
      exact bound
    · intro i protectedPath inGate
      obtain ⟨s⟩ := entry i protectedPath
      obtain ⟨w,hw,original,arrived⟩ := s.arrived actual ((nativeGate_iff ..).mp inGate)
      rcases accounted w hw with wait | old
      · exact List.mem_append_right _ (original ▸ packed wait arrived)
      · exact List.mem_append_left _ (original ▸ old)
    · intro u w v edge ready
      obtain ⟨travel⟩ := edges edge
      exact (nativeGate_iff ..).mpr (travel.precedes actual ((nativeGate_iff ..).mp ready))
    · intro i a z le ready
      exact (nativeGate_iff ..).mpr ((fiber i).downward c (mono i le) ((nativeGate_iff ..).mp ready))
    · apply ih (fun f hf => sub f (List.mem_cons_of_mem _ hf)) leftover (history++delivered)
      · intro w hw
        exact legit w (List.mem_filter.mp hw).1
      · intro w hw
        rcases accounted w hw with p | old
        · by_cases arrived : w.arrived c = true
          · exact .inr (List.mem_append_right _ (packed p arrived))
          · exact .inl (List.mem_filter.mpr ⟨p,by simpa using arrived⟩)
        · exact .inr (List.mem_append_left _ old)

/-- A callback's physical bank after all same-callback relaxations. -/
structure RawLine (T : Type*) where
  fire : Fire
  event : RawRetirement.Event T ℝ≥0
  bank : RawRetirement.Bank T ℝ≥0

def labelledRun {T : Type*} [DecidableEq T] (admit : Fire → T → ℝ≥0 → Bool)
    (rows : T → List (T × ℝ≥0)) (sites : List T) :
    List Fire → List (Stamped T) → RawRetirement.Bank T ℝ≥0 → List (RawLine T)
  | [], _, _ => []
  | c :: later, pending, b =>
    let incoming := (pending.filter (fun w => w.arrived c)).map Stamped.row
    let event : RawRetirement.Event T ℝ≥0 := ⟨incoming,admit c⟩
    let next := RawRetirement.observe b rows sites event
    ⟨c,event,next⟩ :: labelledRun admit rows sites later
      (pending.filter (fun w => !(w.arrived c))) next

theorem labelled_spec {T : Type*} [DecidableEq T] (admit : Fire → T → ℝ≥0 → Bool)
    (rows : T → List (T × ℝ≥0)) (sites : List T) (fs : List Fire) (pending : List (Stamped T))
    (b : RawRetirement.Bank T ℝ≥0) :
    (labelledRun admit rows sites fs pending b).map RawLine.fire = fs ∧
    ∀ line ∈ labelledRun admit rows sites fs pending b, line.event.gate = admit line.fire ∧
      (line.event,line.bank) ∈ RawRetirement.stream rows sites (stampedStream admit fs pending) b := by
  induction fs generalizing pending b with
  | nil => simp [labelledRun]
  | cons c later ih =>
    let ev : RawRetirement.Event T ℝ≥0 := ⟨(pending.filter (fun w => w.arrived c)).map Stamped.row,admit c⟩
    let rem := pending.filter (fun w => !w.arrived c)
    let next := RawRetirement.observe b rows sites ev
    have rest := ih rem next
    constructor
    · simpa only [labelledRun,List.map_cons,List.cons.injEq,true_and] using rest.1
    · intro line seen
      rcases List.mem_cons.mp seen with rfl | below
      · exact ⟨rfl,List.mem_cons_self ..⟩
      · have h := rest.2 line below
        exact ⟨h.1,List.mem_cons_of_mem _ h.2⟩

/-- Return the first concrete post-phase line bearing the actual callback.
Each real event has a unique serial; full equality provides an unambiguous
specification of the same read, independent of how an event array is stored. -/
def lineAt {T : Type*} (log : List (RawLine T)) (c : Fire) : Option (RawLine T) := by
  classical
  exact log.find? (fun line => decide (line.fire = c))

theorem lineAt_actual {T : Type*} (log : List (RawLine T)) (c : Fire)
    (seen : c ∈ log.map RawLine.fire) :
    ∃ line ∈ log, lineAt log c = some line ∧ line.fire = c := by
  classical
  obtain ⟨sample,hs,eq⟩ := List.mem_map.mp seen
  unfold lineAt
  cases h : log.find? (fun line => decide (line.fire = c)) with
  | none => exact False.elim ((List.find?_eq_none.mp h) sample hs (by simp [eq]))
  | some line => exact ⟨line,List.mem_of_find?_eq_some h,rfl,by simpa only [decide_eq_true_eq] using (List.find?_some (p := fun s : RawLine T => decide (s.fire = c)) h)⟩

def rawRead {T : Type*} (log : List (RawLine T)) (i : T) (c : Fire) : Option ℝ :=
  (lineAt log c).bind (fun line => (line.bank.done i).map (fun w => (w : ℝ)))

def Prices.adjusted (x : Prices) (z : ℝ≥0) := passive z x.r x.a x.pm

theorem Prices.adjusted_mono (x : Prices) {u v : ℝ≥0} (h : u ≤ v) :
    x.adjusted u ≤ x.adjusted v := by
  change (u : ℝ) ≤ v at h
  unfold Prices.adjusted passive
  linarith

/-- The original graph supplies all row weights and the meanings of physical
prices. Guarded cuts and priced exterior registrations supply the scheduler
facts; the actual retirements and exactness witnesses are the conclusion. -/
structure PhysicalProgram (l : Ledger) (T V Id : Type*) where
  graph : OriginalOutput.Graph V ℝ≥0 Id
  source : V
  site : T → V
  seed : T → Prop
  leg : T → ℝ≥0 → T → Prop
  truth : T → ℝ≥0
  distance : ∀ i, OriginalOutput.IsDistance graph source (site i) (truth i)
  price : T → Prices
  representsTruth : ∀ i, (truth i : ℝ) = (price i).d
  fiber : T → Ticket l
  addresses : List T
  complete : ∀ i, RawRetirement.Protected seed leg i → i ∈ addresses
  rows : T → List (T × ℝ≥0)
  literal : ∀ {u w v}, leg u w v → (v,w) ∈ rows u
  ordinary : ∀ u v w, (v,w) ∈ rows u → ∃ id, OriginalOutput.Incident graph id (site u) w (site v)
  tight : ∀ {u w v}, leg u w v → truth u+w = truth v
  issued : List (Stamped T)
  honest : ∀ w ∈ issued, OriginalOutput.OriginalWalk graph source (site w.ticket) w.raw
  entry : ∀ i, seed i → Nonempty (Entry l fiber truth (fun v => (price v).adjusted) issued i)
  placement : ∀ {u w v}, leg u w v → Nonempty (PassiveLeg (fiber u) (fiber v) (price u).R (price v).R)

def PhysicalProgram.events {T V Id : Type*} {l : Ledger} (p : PhysicalProgram l T V Id) :=
  stampedStream (nativeGate p.fiber (fun i => (p.price i).adjusted)) l.events p.issued

def PhysicalProgram.log {T V Id : Type*} [DecidableEq T] {l : Ledger}
    (p : PhysicalProgram l T V Id) :=
  labelledRun (nativeGate p.fiber (fun i => (p.price i).adjusted)) p.rows p.addresses
    l.events p.issued (RawRetirement.emptyBank T ℝ≥0)

theorem PhysicalProgram.atTruth {T V Id : Type*} {l : Ledger} (p : PhysicalProgram l T V Id) (i : T) :
    (p.price i).adjusted (p.truth i) = (p.price i).R := by
  simp [Prices.adjusted,Prices.R,p.representsTruth]

theorem PhysicalProgram.calendar {T V Id : Type*} {l : Ledger} (p : PhysicalProgram l T V Id) :
    RawRetirement.ValidStream p.seed p.leg p.truth [] p.events := by
  apply stamped_valid p.fiber p.seed p.leg p.truth (fun i => (p.price i).adjusted) p.issued
  · exact fun w hw => (p.distance _).2 _ (p.honest w hw)
  · exact p.entry
  · intro x w y leg
    simpa only [p.atTruth] using p.placement leg
  · exact fun i {_ _} h => (p.price i).adjusted_mono h
  · exact fun _ h => h
  · exact fun _ h => h
  · exact fun _ h => .inl h

/-- Exactness is for the bank of the computed finite event stream, including
every live propagation within each callback. Each true due receipt is present
at the time its business phase begins. -/
theorem PhysicalProgram.observed {T V Id : Type*} [DecidableEq T] {l : Ledger}
    (p : PhysicalProgram l T V Id) {i : T} (path : RawRetirement.Protected p.seed p.leg i)
    {c : Fire} (real : c ∈ l.events) :
    (∀ z, rawRead p.log i c = some z → z = (p.price i).d) ∧
    ((p.fiber i).Admits c (p.price i).R → rawRead p.log i c = some (p.price i).d) := by
  let admit := nativeGate p.fiber (fun i => (p.price i).adjusted)
  have spec := labelled_spec admit p.rows p.addresses l.events p.issued (RawRetirement.emptyBank T ℝ≥0)
  have seen : c ∈ p.log.map RawLine.fire := by rw [show p.log.map RawLine.fire = l.events from spec.1]; exact real
  obtain ⟨line,present,logged,same⟩ := lineAt_actual p.log c seen
  have pair := spec.2 line present
  have result := RawRetirement.stream_from_empty (D := ℝ≥0) (fun h k => le_antisymm h k)
    p.addresses p.complete p.rows p.literal
    (GraphPropagation.graph_bellman p.distance p.rows p.ordinary) p.tight p.events p.calendar pair.2
  constructor
  · intro z hz
    cases raw : line.bank.done i with
    | none => simp [rawRead,logged,raw] at hz
    | some w =>
      have exactValue := result.1 path raw
      simpa [rawRead,logged,raw,exactValue,p.representsTruth] using hz.symm
  · intro due
    have cut : RawRetirement.InCut line.event i (p.truth i) := by
      unfold RawRetirement.InCut
      rw [pair.1,same]
      apply (nativeGate_iff ..).mpr
      simpa only [p.atTruth] using due
    simp [rawRead,logged,result.2 path cut,p.representsTruth]

/-- Sufficient numerical deadline from the locally enclosing native slice,
or a root already admitted in full. It turns the physical event stream into
the two raw-bank facts used by a high first-group sentinel. -/
inductive DeadlineFrame {l : Ledger} (i : Ticket l) (c : Fire) (penalty : ℝ) : Type where
  | earlier (root : i.root < c.root) : DeadlineFrame i c penalty
  | localRow (same : i.root = c.root) (j : NativeCuts.Slice ℝ) (earlier : Bool)
      (inside : j.Contains c.key) (atCurrent : i.cut c = j.admission earlier)
      (movement : penalty = if earlier then 0 else j.width) : DeadlineFrame i c penalty

theorem DeadlineFrame.admits {l : Ledger} {i : Ticket l} {c : Fire} {gap z : ℝ}
    (frame : DeadlineFrame i c gap) (due : z+gap ≤ c.key) : i.Admits c z := by
  cases frame with
  | earlier root => exact .inl root
  | localRow same j earlier inside atCurrent movement =>
    refine .inr ⟨same,?_⟩
    rw [atCurrent]
    exact NativeCuts.deadline j inside earlier (movement ▸ due)

theorem PhysicalProgram.highBank {T V Id : Type*} [DecidableEq T] {l : Ledger}
    (p : PhysicalProgram l T V Id) {i : T} (path : RawRetirement.Protected p.seed p.leg i)
    (gap : Fire → ℝ)
    (native : ∀ c ∈ l.events, c.root = (p.fiber i).root → Nonempty (DeadlineFrame (p.fiber i) c (gap c))) :
    (∀ c ∈ l.events, ∀ z, rawRead p.log i c = some z → z = (p.price i).d) ∧
    (∀ c ∈ l.events, c.root = (p.fiber i).root → (p.price i).R+gap c ≤ c.key → rawRead p.log i c = some (p.price i).d) := by
  refine ⟨fun c hc => (p.observed path hc).1,?_⟩
  intro c hc localRoot paid
  obtain ⟨frame⟩ := native c hc localRoot
  exact (p.observed path hc).2 (frame.admits paid)

namespace ObservedForest
open MarkTree (Site)

def leftCut (j : NativeCuts.Slice ℝ) : Cut ℝ := ⟨j.lower,false⟩

theorem sliceOrdered (j : NativeCuts.Slice ℝ) {k : ℝ} (inside : j.Contains k) :
    (leftCut j).Included j.rightCut := by
  intro z hz
  change ¬ j.lower ≤ z at hz
  exact j.rightCut.downward ((lt_of_not_ge hz).le.trans inside.1) inside.2

/-- A real observer in an ordered tree carries one native cell at each
ancestor. Only the child containing that observer receives a nested cell.
The other child takes the enclosing left or right cut according to order. -/
inductive Cursor (k : ℝ) : MarkTree.Tree ℝ → Cut ℝ → Cut ℝ → Type where
  | leaf (m : Bool) {lo hi : Cut ℝ} (well : lo.Included hi) : Cursor k (.vertex m) lo hi
  | left {l r : MarkTree.Tree ℝ} {a b : Cut ℝ} (j : NativeCuts.Slice ℝ) (inside : j.Contains k)
      (child : Cursor k l a b) (nestedLeft : (leftCut j).Included a)
      (nestedRight : b.Included j.rightCut) :
      Cursor k (.join l j.width r) (leftCut j) j.rightCut
  | right {l r : MarkTree.Tree ℝ} {a b : Cut ℝ} (j : NativeCuts.Slice ℝ) (inside : j.Contains k)
      (child : Cursor k r a b) (nestedLeft : (leftCut j).Included a)
      (nestedRight : b.Included j.rightCut) :
      Cursor k (.join l j.width r) (leftCut j) j.rightCut

def Cursor.cut {k : ℝ} : {g : MarkTree.Tree ℝ} → {lo hi : Cut ℝ} → Cursor k g lo hi → Site g → Cut ℝ
  | _, _, hi, .leaf .., .vertex _ => hi
  | _, _, _, .left _ _ small _ _, .left x => small.cut x
  | _, _, _, .left j _ _ _ _, .right _ => leftCut j
  | _, _, _, .right j _ _ _ _, .left _ => j.rightCut
  | _, _, _, .right _ _ small _ _, .right x => small.cut x

theorem Cursor.bounds {k : ℝ} {g : MarkTree.Tree ℝ} {lo hi : Cut ℝ} (c : Cursor k g lo hi)
    (x : Site g) : lo.Included (c.cut x) ∧ (c.cut x).Included hi := by
  induction c with
  | leaf _ well => cases x; exact ⟨well,Cut.inc_refl _⟩
  | left j inside _ left right ih =>
    cases x with
    | left x => exact ⟨left.inc_trans (ih x).1,(ih x).2.inc_trans right⟩
    | right x => exact ⟨Cut.inc_refl _,sliceOrdered j inside⟩
  | right j inside _ left right ih =>
    cases x with
    | left x => exact ⟨sliceOrdered j inside,Cut.inc_refl _⟩
    | right x => exact ⟨left.inc_trans (ih x).1,(ih x).2.inc_trans right⟩

/-- Static backward charge on the directed pair in the exact binary tree. -/
def barrier : {g : MarkTree.Tree ℝ} → Site g → Site g → ℝ
  | _, .vertex _, .vertex _ => 0
  | _, .left x, .left y => barrier x y
  | _, .right x, .right y => barrier x y
  | _, .left _, .right _ => 0
  | .join _ h _, .right _, .left _ => h

def Nonnegative : MarkTree.Tree ℝ → Prop
  | .vertex _ => True
  | .join l w r => 0 ≤ w ∧ Nonnegative l ∧ Nonnegative r

theorem barrier_nonneg {g : MarkTree.Tree ℝ} (good : Nonnegative g) (x y : Site g) :
    0 ≤ barrier x y := by
  induction g with
  | vertex => cases x; cases y; exact le_refl _
  | join l w r il ir =>
    cases x <;> cases y
    · exact il good.2.1 _ _
    · exact le_refl _
    · exact good.1
    · exact ir good.2.2 _ _

/-- A common native frame at the LCA proves the full backward case. A
descendant's lower or upper cut only needs to be enclosed at that one node. -/
theorem backward_view {k R S : ℝ} (j : NativeCuts.Slice ℝ) (inside : j.Contains k)
    {src dst : Cut ℝ} (lower : (leftCut j).Included src) (upper : dst.Included j.rightCut)
    (paid : R+j.width ≤ S) : NativeCuts.LegView src dst R S := by
  apply NativeCuts.LegView.backward j.nominal j.width paid
  · intro z hz
    apply lower
    exact j.before_start inside hz false
  · intro z atTarget
    exact j.below_nominal_end (upper atTarget)

/-- The ancestor stack, the two leaf addresses, and one static price
inequality imply the full predecessor-closure case split for any observer.
The proof never takes a per-observer protected-leg hypothesis. -/
theorem Cursor.legView {k : ℝ} {g : MarkTree.Tree ℝ} {lo hi : Cut ℝ} (c : Cursor k g lo hi)
    (good : Nonnegative g) (x y : Site g) (R S : ℝ) (paid : R+barrier x y ≤ S) :
    NativeCuts.LegView (c.cut x) (c.cut y) R S := by
  induction c with
  | leaf m well =>
    cases x; cases y
    exact .outside (by simpa [barrier] using paid) rfl
  | left j inside child low high ih =>
    cases x with
    | left x =>
      cases y with
      | left y => exact ih good.2.1 x y paid
      | right y =>
        exact .ordered (by simpa [barrier] using paid) (low.inc_trans (child.bounds x).1)
    | right x =>
      cases y with
      | left y =>
        exact backward_view j inside (Cut.inc_refl _) ((child.bounds y).2.inc_trans high) paid
      | right y =>
        exact .outside (by have nonneg := barrier_nonneg good.2.2 x y; change R+barrier x y ≤ S at paid; linarith) rfl
  | right j inside child low high ih =>
    cases x with
    | left x =>
      cases y with
      | left y =>
        exact .outside (by have nonneg := barrier_nonneg good.2.1 x y; change R+barrier x y ≤ S at paid; linarith) rfl
      | right y =>
        exact .ordered (by simpa [barrier] using paid) ((child.bounds y).2.inc_trans high)
    | right x =>
      cases y with
      | left y =>
        exact backward_view j inside (low.inc_trans (child.bounds x).1) (Cut.inc_refl _) paid
      | right y => exact ih good.2.2 x y paid

/-- The remaining placement information now consists only of one registered
structural address per ticket and one nested native stack per actual observer.
The per-observer admission hypothesis is derived from them simultaneously. -/
structure RootView (l : Ledger) (T : Type*) (fiber : T → Ticket l) (root : Nat) where
  tree : MarkTree.Tree ℝ
  nonnegative : Nonnegative tree
  address : T → Site tree
  lower : Fire → Cut ℝ
  upper : Fire → Cut ℝ
  cursor : ∀ c ∈ l.events, c.root = root → Cursor c.key tree (lower c) (upper c)
  readCut : ∀ i, (fiber i).root = root → ∀ c (real : c ∈ l.events) (localRoot : c.root = root),
    (fiber i).cut c = (cursor c real localRoot).cut (address i)

def RootView.leg {T : Type*} {l : Ledger} {fiber : T → Ticket l} {root : Nat}
    (view : RootView l T fiber root) {x y : T} (src : (fiber x).root = root)
    (dst : (fiber y).root = root) {R S : ℝ} (paid : R+barrier (view.address x) (view.address y) ≤ S) :
    PassiveLeg (fiber x) (fiber y) R S := by
  apply PassiveLeg.localRow (src.trans dst.symm)
  intro c real here
  have localRoot := here.trans src
  rw [view.readCut x src c real localRoot,view.readCut y dst c real localRoot]
  exact (view.cursor c real localRoot).legView view.nonnegative _ _ _ _ paid

def Cursor.site {k : ℝ} : {g : MarkTree.Tree ℝ} → {lo hi : Cut ℝ} → Cursor k g lo hi → Site g
  | _, _, _, .leaf m _ => .vertex m
  | _, _, _, .left _ _ child _ _ => .left child.site
  | _, _, _, .right _ _ child _ _ => .right child.site

/-- The binary path lookup returns the actual LCA interval, both directed
barriers, and the cut of the virtual ticket in the current observation. -/
structure Encounter {k : ℝ} {g : MarkTree.Tree ℝ} {lo hi : Cut ℝ}
    (c : Cursor k g lo hi) (i : Site g) where
  cell : NativeCuts.Slice ℝ
  earlier : Bool
  contains : cell.Contains k
  here : c.cut i = cell.admission earlier
  writerCharge : barrier c.site i = if earlier then cell.width else 0
  dueCharge : barrier i c.site = if earlier then 0 else cell.width

def Cursor.encounter {k : ℝ} {g : MarkTree.Tree ℝ} {lo hi : Cut ℝ} (c : Cursor k g lo hi)
    (i : Site g) (distinct : c.site ≠ i) : Encounter c i := by
  induction c with
  | leaf m _ => cases i; exact False.elim (distinct rfl)
  | left j inside child _ _ ih =>
    cases i with
    | left i =>
      have ne : child.site ≠ i := fun h => distinct (congrArg Site.left h)
      let e := ih i ne
      exact ⟨e.cell,e.earlier,e.contains,e.here,e.writerCharge,e.dueCharge⟩
    | right i => exact ⟨j,false,inside,rfl,rfl,rfl⟩
  | right j inside child _ _ ih =>
    cases i with
    | left i => exact ⟨j,true,inside,rfl,rfl,rfl⟩
    | right i =>
      have ne : child.site ≠ i := fun h => distinct (congrArg Site.right h)
      let e := ih i ne
      exact ⟨e.cell,e.earlier,e.contains,e.here,e.writerCharge,e.dueCharge⟩

def RootView.writer {T : Type*} {l : Ledger} {fiber : T → Ticket l} {root : Nat}
    (view : RootView l T fiber root) {i : T} (home : (fiber i).root = root)
    (p : Fire) (real : p ∈ l.events) (localRoot : p.root = root)
    (distinct : (view.cursor p real localRoot).site ≠ view.address i)
    (x : Prices) (budget : ℝ) (positive : 0 < budget) (own : budget ≤ x.a) (native : x.pm ≤ x.r)
    (paid : p.key+barrier (view.cursor p real localRoot).site (view.address i) ≤ x.d-x.r+budget/8) :
    WriterPlace (fiber i) p x := by
  let e := (view.cursor p real localRoot).encounter (view.address i) distinct
  apply WriterPlace.localRow (localRoot.trans home.symm) e.cell e.earlier e.contains
    ((view.readCut i home p real localRoot).trans e.here) budget positive own native
  exact e.writerCharge ▸ paid

def RootView.deadline {T : Type*} {l : Ledger} {fiber : T → Ticket l} {root : Nat}
    (view : RootView l T fiber root) {i : T} (home : (fiber i).root = root)
    (c : Fire) (real : c ∈ l.events) (localRoot : c.root = root)
    (distinct : (view.cursor c real localRoot).site ≠ view.address i) :
    DeadlineFrame (fiber i) c (barrier (view.address i) (view.cursor c real localRoot).site) := by
  let e := (view.cursor c real localRoot).encounter (view.address i) distinct
  exact .localRow (home.trans localRoot.symm) e.cell e.earlier e.contains
    ((view.readCut i home c real localRoot).trans e.here) e.dueCharge

end ObservedForest

/-- Construct an interior high destination's receipt from its original
physical queue, with zero requirements on the exterior first high's
geographically separate I bank. -/
def PhysicalProgram.receipt {T V Id : Type*} [DecidableEq T] {l : Ledger}
    (p : PhysicalProgram l T V Id) {i : T} (path : RawRetirement.Protected p.seed p.leg i)
    (v : High l) (prices : p.price i = v.price) (reads : v.banks.retired = rawRead p.log i)
    (roots : v.banks.root = (p.fiber i).root) (gap : Fire → ℝ)
    (ownGap : gap v.J ≤ 2*v.price.r/65536)
    (native : ∀ c ∈ l.events, c.root = (p.fiber i).root → Nonempty (DeadlineFrame (p.fiber i) c (gap c))) :
    HighReceipt v := by
  have read := p.highBank path gap native
  refine ⟨gap,ownGap,?_,?_⟩
  · simpa only [reads,prices] using read.1
  · intro c hc shared deadline
    rw [reads]
    rw [← prices] at deadline ⊢
    exact read.2 c hc (shared.trans roots) deadline

end UndirectedSSSP.ProxyCalendar

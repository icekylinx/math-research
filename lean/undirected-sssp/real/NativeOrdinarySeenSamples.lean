import NativeOrdinaryPublishedLabels
import NativeOrdinaryWorldCallBudget

/-! A sample of a warm or retiring child has already passed through a
fresh original-copy publication. A retained sample need not be repeated
in the last callback's output batch. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinarySeenSamples
open scoped NNReal
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeBranchDispatch (atom)
open NativeBranchLightGraph (input connected)
open NativeBranchAtomPrograms (start)
open NativeOrdinaryAddresses (mark)
set_option quotPrecheck false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096
variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P)
variable (i : Fin (r.2.tail.length+1))
local notation "child" => atom P ((NativeBranchPieceChildren.anchors P r).get i)
local notation "V" => NativeBranchAtomPrograms.vertices P child
local notation "home" => NativeBranchAtomPrograms.site P child
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "local_" => input P child
local notation "conn" => connected P child
local notation "src" => start P child
local notation "pts" => NativeSubatomPositiveRoutes.anchors local_ conn src 0
local notation "point" => home ∘ (pts).site
local notation "G" => OriginalSSSP.Graph P.edges
local notation "q" => NativeOrdinaryPacketService.width P r saved
local notation "pos" => (plan).positive
local notation "span" => NativeOrdinaryPacketService.spans P r saved i
local notation "tree" => NativeClippedDiscovery.tree local_ q conn src 0 4 (Nat.zero_lt_succ 3) pos
local notation "clock" => (tree).erase mark
local notation "K" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph local_ conn src 0) (NativeSubatomZeroNames.zero local_ conn src 0)).1
local notation "sample" => NativePhysicalCalendar.Sample (Fin K) (Fin K) clock
local notation "handle" => NativeSubatomBusinessRows.handle local_ conn src 0
local notation "roads" => fun j => NativeOrdinaryPacketService.project P r i (NativeSubatomBusinessRows.issued local_ conn src 0 j)


local notation "session" => NativeOrdinaryService.Session local_ conn src 0 4 (Nat.zero_lt_succ 3) q pos span
local notation "live" => NativeOrdinaryCallbackRuntime.Live P r saved i

def Covered (st : session) : Prop := ∀e∈st.state.samples,∀p,e.before.direct e.handle=some p →
  ∀c : LocalCopies.Copy V,handle c=e.handle → NativeOrdinaryPublishedLabels.Seen P (home c.site) p

theorem advance (j : Nat) (m : live) (box : NativeOrdinaryCallbackRuntime.Mail P)
    (old : Covered P r saved i m.resident)
    (published : ∀x p,(x,p)∈NativeOrdinaryOriginalReadings.readings P r saved i j m box → NativeOrdinaryPublishedLabels.Seen P x p) :
    Covered P r saved i (((NativeOrdinaryCallbackRuntime.install P r saved i).call j m box).1.resident) := by
  let f := NativeOrdinaryExteriorHistory.frame P r saved j
  let ds := NativeOrdinaryMailbox.receive P r i box.bank box.law f.slice.lower
  let out := ((NativeOrdinaryCallbackRuntime.install P r saved i).call j m box).1.resident
  have bound := (NativeOrdinaryArchiveReceipts.read local_ conn src 0 4 (Nat.zero_lt_succ 3) q pos span roads m.resident f ds m.valid m.sound).1
  change out.state.samples=NativeOrdinaryArchiveReceipts.fresh m.resident.state.samples out.state.samples++m.resident.state.samples at bound
  intro e he p read c named
  change e∈out.state.samples at he
  rw [bound] at he
  rcases List.mem_append.mp he with fresh|past
  · exact published _ _ ((NativeOrdinaryOriginalReadings.issued P r saved i m.resident.state.samples out.state.samples _ _).mpr
      ⟨e,fresh,read,c,named,rfl⟩)
  · exact old e past p read c named

section Origin
open NativeOrdinaryWorldFunding (pending)
open NativeColdOrder (Item)
open NativeOrdinaryWorldSweep (Driver Acc sweep)
open NativeOrdinaryWorldCalls (Call)
variable {A S M : Type} {h k : Nat}
private theorem positive [DecidableEq M] (m : M) (i : Fin (k+1)) (xs : List (Item M h k))
    (found : Item.hot i m∈xs) : 0<pending (fun a => if a=m then 1 else 0) xs := by
  induction xs with
  | nil => cases found
  | cons x xs ih =>
    rcases List.mem_cons.mp found with rfl|later
    · change 0<(if m=m then 1 else 0)+pending _ xs
      rw [if_pos rfl];omega
    · have rest := ih later
      cases x <;> simp only [pending,List.map_cons,List.sum_cons,Nat.zero_add] at * <;> omega

theorem source (d : Driver A S M h k) (items : List (Item M h k)) (s : Acc S M h k) (blank : s.reverse=[])
    (i : Fin (k+1)) (m : M) (held : Item.hot i m∈(sweep d items s).reverse) :
    ∃c∈NativeOrdinaryWorldCalls.sweep d items s,(d.visit c.index c.memo c.before).2=some m := by
  classical
  let weight := fun a : M => if a=m then 1 else 0
  let xs := NativeOrdinaryWorldCalls.sweep d items s
  have paid := NativeOrdinaryWorldCallBudget.sweep_saved d weight items s
  have got := positive m i _ held
  by_contra! missing
  have empty : xs.map (NativeOrdinaryWorldCallBudget.kept d weight)=xs.map (fun _ => 0) := by
    have agree {X : Type} (f g : X→Nat) (ys : List X)
        (pointwise : ∀e∈ys,f e=g e) : ys.map f=ys.map g := by
      induction ys with
      | nil => rfl
      | cons z zs ih =>
        change f z :: zs.map f=g z :: zs.map g
        rw [pointwise z List.mem_cons_self,ih (fun t ht => pointwise t (List.mem_cons_of_mem _ ht))]
    apply agree
    intro c present
    have false_ := missing c present
    cases read : (d.visit c.index c.memo c.before).2 with
    | none => simp [NativeOrdinaryWorldCallBudget.kept,read]
    | some other =>
      have distinct : other≠m := fun same => false_ (same ▸ read)
      simp [NativeOrdinaryWorldCallBudget.kept,read,weight,distinct]
  change pending weight (sweep d items s).reverse=pending weight s.reverse+(xs.map _).sum at paid
  have zero (ys : List (Call S M k)) : (ys.map (fun _ => (0:Nat))).sum=0 := by
    induction ys with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [empty,blank,show pending weight ([] : List (Item M h k))=0 from rfl,zero,Nat.zero_add] at paid
  change 0<pending weight (sweep d items s).reverse at got
  exact (Nat.ne_of_gt got) paid
end Origin

open NativeOrdinaryDistributedAgenda (entry registered offsets)
open NativeOrdinaryWorldContinuations (Backed)
open NativeOrdinaryDistributedSweep (Memo)
local notation "I" => Fin (rows P).length
local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "stream" => NativeOrdinaryTicketDispatch.stream P
local notation "prefix_" => NativeOrdinaryPublishedLabels.prefix_ P
local notation "tasks" => NativeOrdinaryOutputAgenda.plans P
local notation "tick_" => NativeOrdinaryOutputAgenda.visit P tasks (offsets P)
def Current (past : List (A×Nat)) := ∀key : I,Backed
  (fun m : Memo P (entry P key) (registered P key) => Covered P (entry P key) (registered P key) m.1 m.2.resident)
  ((prefix_ past).caches.read key).items

local notation "World_" => NativeOrdinaryDistributedSweep.Shared P × NativeOrdinaryOriginalBook.Book P
local notation "Call_" => fun key : I => NativeOrdinaryWorldCalls.Call
  (NativeOrdinaryDistributedSweep.Shared P × NativeOrdinaryOriginalBook.Book P)
  (NativeOrdinaryDistributedSweep.Memo P (entry P key) (registered P key)) (entry P key).2.tail.length

def CoveredCallAt (j : Nat) (c : NativeOrdinaryWorldCalls.Call World_
    (NativeOrdinaryDistributedSweep.Memo P r saved) r.2.tail.length) : Prop :=
  Covered P r saved c.memo.1 (((NativeOrdinaryCallbackRuntime.install P r saved c.memo.1).call j c.memo.2 c.before.1.mail).1.resident)

abbrev CoveredCall (k : Fin (NativeBranchPieceCalendars.rows P).length) (j : Nat) := CoveredCallAt P (entry P k) (registered P k) j

def CalledAt (j : Nat) (cache : NativeOrdinaryDistributedSweep.Cache P r saved) (w : World_)
    (c : NativeOrdinaryWorldCalls.Call World_ (NativeOrdinaryDistributedSweep.Memo P r saved) r.2.tail.length) : Prop :=
  c∈NativeOrdinaryPublishedLabels.calls P r saved j cache w

abbrev Called (k : Fin (NativeBranchPieceCalendars.rows P).length) (past : List (A×Nat)) (a : A) := CalledAt P (entry P k) (registered P k)
  (a.val-(offsets P).get k) ((prefix_ past).caches.read k) (prefix_ past).shared

def BackedAt (j : Nat) (cache : NativeOrdinaryDistributedSweep.Cache P r saved) (w : World_) : Prop :=
  Backed (fun m : Memo P r saved => Covered P r saved m.1 m.2.resident)
    (((NativeOrdinaryOutputSweep.compile P r saved).tick j cache w).1.items)

abbrev BackedTick (k : Fin (NativeBranchPieceCalendars.rows P).length) (j : Nat) := BackedAt P (entry P k) (registered P k) j

private theorem callback (k : Fin (NativeBranchPieceCalendars.rows P).length) (past rest : List (A×Nat)) (a : A) (whole : past++(a,k.val)::rest=stream)
    (old : Current P past) :
    ∀c : Call_ k,Called P k past a c → CoveredCall P k (a.val-(offsets P).get k) c := by
  let j := a.val-(offsets P).get k
  let st := prefix_ past
  let cache := st.caches.read k
  have fresh (p : NativeColdPivot.Pivot (Fin n) (NativeBranchPieceAccess.height P (entry P k).1) (entry P k).2.tail.length) :
      (fun m : Memo P (entry P k) (registered P k) => Covered P (entry P k) (registered P k) m.1 m.2.resident) ((NativeOrdinaryOutputSweep.driver P (entry P k) (registered P k) j).start p) := by
    change Covered P (entry P k) (registered P k) p.index (((NativeOrdinaryOnlineService.direct (NativeOrdinaryCallbackRuntime.install P (entry P k) (registered P k)) p.index).openAt p.key).resident)
    rw [NativeOrdinaryOnlineService.direct_at]
    intro e h;cases h
  intro c logged
  have kept := NativeOrdinaryWorldCalls.backed (NativeOrdinaryOutputSweep.driver P (entry P k) (registered P k) j) (fun m : Memo P (entry P k) (registered P k) => Covered P (entry P k) (registered P k) m.1 m.2.resident) fresh cache.items
    ⟨st.shared,cache.opened,[],0,0,0,0⟩ (old k) c logged
  exact advance P (entry P k) (registered P k) c.memo.1 j c.memo.2 c.before.1.mail kept (fun x p h => ⟨past,a,k,rest,whole,c,logged,h⟩)

private theorem tick (k : Fin (NativeBranchPieceCalendars.rows P).length) (past rest : List (A×Nat)) (a : A) (whole : past++(a,k.val)::rest=stream) (old : Current P past) :
    BackedTick P k (a.val-(offsets P).get k) ((prefix_ past).caches.read k) (prefix_ past).shared := by
  let j := a.val-(offsets P).get k
  let st := prefix_ past
  let cache := st.caches.read k
  let start : NativeOrdinaryWorldSweep.Acc (NativeOrdinaryDistributedSweep.Shared P × NativeOrdinaryOriginalBook.Book P)
      (NativeOrdinaryDistributedSweep.Memo P (entry P k) (registered P k)) (NativeBranchPieceAccess.height P (entry P k).1) (entry P k).2.tail.length :=
    ⟨st.shared,cache.opened,[],0,0,0,0⟩
  let stop := NativeOrdinaryWorldSweep.sweep (NativeOrdinaryOutputSweep.driver P (entry P k) (registered P k) j) cache.items start
  intro child m retained
  change NativeColdOrder.Item.hot child m∈stop.reverse.reverse at retained
  obtain ⟨c,actual,back⟩ := source (NativeOrdinaryOutputSweep.driver P (entry P k) (registered P k) j) cache.items start rfl child m (List.mem_reverse.mp retained)
  have covered := callback P k past rest a whole old c actual
  let called := ((NativeOrdinaryCallbackRuntime.install P (entry P k) (registered P k) c.memo.1).call j c.memo.2 c.before.1.mail).1
  let direct := NativeOrdinaryOnlineService.direct (NativeOrdinaryCallbackRuntime.install P (entry P k) (registered P k))
  let raw := ((direct c.memo.1).call j c.memo.2 c.before.1.mail).1
  have eq : raw=called := by dsimp only [raw,called,direct];rw [NativeOrdinaryOnlineService.direct_at]
  change (if raw.resident.cache.isSome then some (⟨c.memo.1,raw⟩ : Memo P (entry P k) (registered P k)) else none)=some m at back
  rw [eq] at back
  split at back
  · obtain rfl := Option.some.inj back;exact covered
  · contradiction

theorem history (past rest : List (A×Nat)) (whole : past++rest=stream) : Current P past := by
  induction past using List.reverseRecOn generalizing rest with
  | nil =>
    intro k idx mem found
    let start := NativeOrdinaryOutputAgenda.initial P tasks
    change NativeColdOrder.Item.hot idx mem∈(start.caches.read k).items at found
    rw [show start.caches.read k=((tasks).read k).fresh from NativeOrdinaryWorldBanks.prepared _ k,
      show (tasks).read k=NativeOrdinaryOutputSweep.compile P (entry P k) (registered P k) from NativeOrdinaryWorldBanks.prepared _ k] at found
    change NativeColdOrder.Item.hot idx mem∈[NativeColdOrder.Item.cold _] at found
    cases List.mem_singleton.mp found
  | append_singleton past z ih =>
    obtain ⟨a,t⟩ := z
    have before : past++(a,t)::rest=stream := by simpa only [List.append_assoc,List.singleton_append] using whole
    have prev := ih ((a,t)::rest) before
    have split_ : prefix_ (past++[(a,t)])=tick_ a t (prefix_ past) := by simp [NativeOrdinaryPublishedLabels.prefix_,List.foldl_append]
    intro key
    rw [split_]
    unfold NativeOrdinaryOutputAgenda.visit
    split
    next inside =>
      let slot : I := ⟨t,inside⟩
      by_cases same : slot=key
      · obtain rfl := same
        dsimp only
        rw [NativeOrdinaryWorldBanks.written,show (tasks).read slot=NativeOrdinaryOutputSweep.compile P (entry P slot) (registered P slot)
          from NativeOrdinaryWorldBanks.prepared _ slot]
        exact tick P slot past rest a before prev
      · dsimp only
        rw [NativeOrdinaryWorldBanks.other _ slot key _ same]
        exact prev key
    next => exact prev key

theorem seen (k : Fin (NativeBranchPieceCalendars.rows P).length) (past rest : List (A×Nat)) (a : A) (whole : past++(a,k.val)::rest=stream) :
    ∀c : Call_ k,Called P k past a c → CoveredCall P k (a.val-(offsets P).get k) c :=
  callback P k past rest a whole (history P past ((a,k.val)::rest) whole)

end UndirectedSSSP.NativeOrdinarySeenSamples

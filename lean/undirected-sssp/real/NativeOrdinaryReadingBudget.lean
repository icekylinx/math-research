import NativeOrdinaryOriginalReadings
import NativeOrdinaryWorldCallBudget
import NativeOrdinaryDistributedProbeLedger
import NativeOrdinaryExteriorRowWork

/-! Charge each physical output to the unique retirements of installed copy
handles. Dropped children surrender their unused balance at their final call. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryReadingBudget
open scoped NNReal
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeBranchDispatch (atom)
open NativeBranchLightGraph (input connected)
open NativeBranchAtomPrograms (start)
open NativeOrdinaryAddresses (mark)
set_option quotPrecheck false
set_option maxHeartbeats 600000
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
local notation "tree" => NativeClippedDiscovery.tree local_ q conn src 0 4 (by decide) pos
local notation "clock" => (tree).erase mark
local notation "K" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph local_ conn src 0) (NativeSubatomZeroNames.zero local_ conn src 0)).1
local notation "sample" => NativePhysicalCalendar.Sample (Fin K) (Fin K) clock
local notation "handle" => NativeSubatomBusinessRows.handle local_ conn src 0
local notation "roads" => fun j => NativeOrdinaryPacketService.project P r i (NativeSubatomBusinessRows.issued local_ conn src 0 j)

open NativeOrdinaryOriginalReadings (aliases copies prepare readings)
local notation "table" => aliases P r i
local notation "publish" => prepare P r saved i
local notation "Live" => NativeOrdinaryCallbackRuntime.Live P r saved i

def potential (archive : List sample) :=
  (archive.map (fun z => ((table).get z.handle).length)).sum

theorem atMost (archive : List sample) (unique : (archive.map NativePhysicalCalendar.Sample.handle).Nodup) :
    potential P r saved i archive≤4*V := by
  let fee (k : Fin K) := ((table).get k).length
  have all := NativeBucketQueries.bucket_volume handle (copies V)
  change (∑k : Fin K,fee k)=(copies V).length at all
  rw [←NativeOrdinaryOriginalReadings.size,←all]
  change (archive.map (fee ∘ NativePhysicalCalendar.Sample.handle)).sum≤_
  rw [←List.map_map,←List.sum_toFinset _ unique]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem batch (old next : List sample)
    (ordered : next=NativeOrdinaryArchiveReceipts.fresh old next++old) :
    (publish old next).length+potential P r saved i old≤potential P r saved i next := by
  let visit (z : sample) : List (Fin n×ℝ≥0) := match z.before.direct z.handle with
    | none => [] | some p => ((table).get z.handle).map (fun (c : LocalCopies.Copy V) => (home c.site,p))
  have cost (zs : List sample) : (zs.flatMap visit).length≤potential P r saved i zs := by
    induction zs with
    | nil => simp [potential]
    | cons z zs ih =>
      have one : (visit z).length≤((table).get z.handle).length := by
        dsimp only [visit];split <;> simp
      change (visit z++zs.flatMap visit).length≤((table).get z.handle).length+potential P r saved i zs
      rw [List.length_append];exact Nat.add_le_add one ih
  change ((NativeOrdinaryArchiveReceipts.fresh old next).flatMap visit).length+potential P r saved i old≤potential P r saved i next
  calc _ ≤ potential P r saved i (NativeOrdinaryArchiveReceipts.fresh old next)+potential P r saved i old :=
            Nat.add_le_add_right (cost _) _
       _ = potential P r saved i next := by
         conv_rhs => rw [ordered]
         simp [potential]

end UndirectedSSSP.NativeOrdinaryReadingBudget
namespace UndirectedSSSP.NativeOrdinaryReadingDebits
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeOrdinaryDistributedSweep (Memo Cache Shared)
open NativeOrdinaryWorldFunding (pending unused)
open NativeOrdinaryWorldCalls (Call)
open NativeOrdinaryDistributedAgenda (entry registered plans offsets Runtime)
open scoped NNReal BigOperators
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 500000
variable {n m h : Nat} (P : Input n m h) (r : Packet P) (saved : r∈rows P)
local notation "M" => Memo P r saved
local notation "C" => Fin (r.2.tail.length+1)
local notation "d" => NativeOrdinaryDistributedSweep.driver P r saved
local notation "code" => NativeOrdinaryDistributedSweep.compile P r saved
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "calls" => NativeOrdinaryDistributedCalls.calls P r saved
local notation "after_" => NativeOrdinaryDistributedCalls.checkpoint P r saved

def extent (a : NativeBranchDispatch.Atom P) := 4*NativeBranchAtomPrograms.vertices P a
def quota (i : C) := extent P (NativeBranchDispatch.atom P ((NativeBranchPieceChildren.anchors P r).get i))
def used (mem : M) := NativeOrdinaryReadingBudget.potential P r saved mem.1 mem.2.resident.state.samples
def remaining (mem : M) := quota P r mem.1-used P r saved mem
def cost (j : Nat) (c : Call (Shared P) M r.2.tail.length) :=
  (NativeOrdinaryOriginalReadings.readings P r saved c.memo.1 j c.memo.2 c.before.mail).length

private theorem openAt (j : Nat) (p) : remaining P r saved ((d j).start p)=quota P r p.index := by
  change quota P r p.index-NativeOrdinaryReadingBudget.potential P r saved p.index
    (((NativeOrdinaryOnlineService.direct (NativeOrdinaryCallbackRuntime.install P r saved) p.index).openAt p.key).resident.state.samples)=_
  rw [NativeOrdinaryOnlineService.direct_at]
  exact Nat.sub_zero _

private theorem funded (j : Nat) (c : Call (Shared P) M r.2.tail.length) :
    cost P r saved j c+NativeOrdinaryWorldCallBudget.kept (d j) (remaining P r saved) c≤remaining P r saved c.memo := by
  let i := c.memo.1
  let old := c.memo.2
  let debit := after_ j c
  let out := (NativeOrdinaryCallbackRuntime.install P r saved i).call j old c.before.mail
  let ds := NativeOrdinaryMailbox.receive P r i c.before.mail.bank c.before.mail.law (NativeOrdinaryExteriorHistory.frame P r saved j).slice.lower
  have order := NativeOrdinaryHandoff.order P r saved i old.resident j ds old.valid old.sound
  have spent : cost P r saved j c+used P r saved c.memo≤used P r saved debit :=
    NativeOrdinaryReadingBudget.batch P r saved i old.resident.state.samples out.1.resident.state.samples order.1
  have cap : used P r saved debit≤quota P r i := NativeOrdinaryReadingBudget.atMost P r saved i out.1.resident.state.samples out.1.valid.1.1
  let raw := (NativeOrdinaryOnlineService.direct (NativeOrdinaryCallbackRuntime.install P r saved) i).call j old c.before.mail
  have eq : raw=out := by dsimp only [raw,out];rw [NativeOrdinaryOnlineService.direct_at]
  change cost P r saved j c+
    ((if raw.1.resident.cache.isSome then some (⟨i,raw.1⟩ : M) else none).map (remaining P r saved)).getD 0≤quota P r i-used P r saved c.memo
  rw [eq];split
  · change _+(quota P r i-used P r saved debit)≤_
    omega
  · change _+0≤_
    omega

def credit (st : Cache P r saved) := unused (quota P r) st.opened+pending (remaining P r saved) st.items
def debits (j : Nat) (st : Cache P r saved) (world : Shared P) := ((calls j st world).map (cost P r saved j)).sum

theorem tick (j : Nat) (st : Cache P r saved) (world : Shared P) :
    debits P r saved j st world+credit P r saved (((code).tick j st world).1)≤credit P r saved st := by
  let start : NativeOrdinaryWorldSweep.Acc (Shared P) M (NativeBranchPieceAccess.height P r.1) r.2.tail.length :=
    ⟨world,st.opened,[],0,0,0,0⟩
  let stop := NativeOrdinaryWorldSweep.sweep (d j) st.items start
  have balance := NativeOrdinaryWorldCallBudget.spent (d j) (remaining P r saved) (quota P r)
    (NativeOrdinaryDistributedProbeLedger.valid P r saved j) (openAt P r saved j) (cost P r saved j) (funded P r saved j) st.items start
  change debits P r saved j st world+unused (quota P r) stop.opened+pending (remaining P r saved) stop.reverse≤
    unused (quota P r) st.opened+0+pending (remaining P r saved) st.items at balance
  change _+(unused (quota P r) stop.opened+pending (remaining P r saved) stop.reverse.reverse)≤_
  have flip : pending (remaining P r saved) stop.reverse.reverse=pending (remaining P r saved) stop.reverse := by simp [pending,List.map_reverse,List.sum_reverse]
  rw [flip]
  exact (Nat.add_assoc ..).symm.le.trans (balance.trans_eq (by simp [credit]))

end UndirectedSSSP.NativeOrdinaryReadingDebits
namespace UndirectedSSSP.NativeOrdinaryReadingTotal
open scoped BigOperators
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (rows)
open NativeOrdinaryDistributedAgenda (Runtime entry registered plans offsets)
open NativeOrdinaryReadingDebits (debits credit extent quota)
variable {n m h : Nat} (P : Input n m h)
set_option quotPrecheck false
set_option maxHeartbeats 500000
local notation "I" => Fin (rows P).length
local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "visit_" => NativeOrdinaryDistributedAgenda.visit P (plans P) (offsets P)
local notation "initial_" => NativeOrdinaryDistributedAgenda.initial P (plans P)

def stock (s : Runtime P) := ∑k : I,credit P (entry P k) (registered P k) (s.caches.read k)

def charge (a : A) (slot : Nat) (s : Runtime P) := if room : slot<(rows P).length then
  let k : I := ⟨slot,room⟩
  debits P (entry P k) (registered P k) (a.val-(offsets P).get k) (s.caches.read k) s.shared else 0

theorem ticket (a : A) (slot : Nat) (s : Runtime P) :
    charge P a slot s+stock P (visit_ a slot s)≤stock P s := by
  unfold NativeOrdinaryDistributedAgenda.visit charge
  split
  · rename_i ok
    let k : I := ⟨slot,ok⟩
    let j := a.val-(offsets P).get k
    let out := ((plans P).read k).tick j (s.caches.read k) s.shared
    let next : Runtime P := ⟨out.2,s.caches.write k out.1⟩
    let account := fun (st : Runtime P) (i : I) => credit P (entry P i) (registered P i) (st.caches.read i)
    let spent := debits P (entry P k) (registered P k) j (s.caches.read k) s.shared
    have same := Finset.sum_congr (s₁:=Finset.univ.erase k) (s₂:=Finset.univ.erase k) rfl (f:=account next) (g:=account s)
      (fun x mem => by dsimp only [account,next];rw [NativeOrdinaryWorldBanks.other _ k x _ (Ne.symm (Finset.mem_erase.mp mem).1)])
    have built : (plans P).read k=NativeOrdinaryDistributedSweep.compile P (entry P k) (registered P k) := NativeOrdinaryWorldBanks.prepared _ k
    have part : spent+account next k≤account s k := by
      dsimp only [account,next];rw [NativeOrdinaryWorldBanks.written]
      dsimp only [out];rw [built]
      exact NativeOrdinaryReadingDebits.tick P (entry P k) (registered P k) j (s.caches.read k) s.shared
    change spent+(∑x,account next x)≤∑x,account s x
    let others := (Finset.univ.erase k).sum (account s)
    calc
      _ = spent+((Finset.univ.erase k).sum (account next)+account next k) :=
        congrArg (spent+·) (Finset.sum_erase_add _ (account next) (Finset.mem_univ k)).symm
      _ = others+(spent+account next k) := by rw [same];exact Nat.add_left_comm ..
      _ ≤ others+account s k := Nat.add_le_add_left part others
      _ = _ := Finset.sum_erase_add _ (account s) (Finset.mem_univ k)
  · simp

/-- Replay only the observed work counter differences at the actual successive
states, in the same order as the production SCC dispatcher. -/
def measured : List (A×Nat)→Runtime P→Nat
  | [],_ => 0
  | q::qs,s => charge P q.1 q.2 s+measured qs (visit_ q.1 q.2 s)

theorem prefix_ (xs : List (A×Nat)) (s : Runtime P) :
    measured P xs s+stock P (xs.foldl (fun st z => visit_ z.1 z.2 st) s)≤stock P s := by
  induction xs generalizing s with
  | nil => simp [measured]
  | cons a xs ih =>
    have first := ticket P a.1 a.2 s
    have rest := ih (visit_ a.1 a.2 s)
    simp only [measured,List.foldl_cons]
    omega

theorem start : stock P initial_≤4*n := by
  let funds := fun r : NativeBranchPieceCalendars.Packet P => ∑i : Fin (r.2.tail.length+1),quota P r i
  have each (k : I) : credit P (entry P k) (registered P k) ((initial_).caches.read k)=funds (entry P k) := by
    have fresh : (initial_).caches.read k=((plans P).read k).fresh := NativeOrdinaryWorldBanks.prepared _ k
    have built : (plans P).read k=NativeOrdinaryDistributedSweep.compile P (entry P k) (registered P k) := NativeOrdinaryWorldBanks.prepared _ k
    rw [fresh,built]
    change NativeOrdinaryWorldFunding.unused (quota P (entry P k)) (Vector.replicate _ false)+0=_
    simp [NativeOrdinaryWorldFunding.unused,funds]
  have evaluate : stock P initial_=((rows P).map funds).sum := by
    unfold stock;rw [Finset.sum_congr rfl (fun k _ => each k)]
    let g := fun k : I => funds (entry P k)
    have listEq : ((List.finRange _).map g).sum=∑k,g k := by
      rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
    rw [←listEq,List.finRange,List.map_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map (rows P) funds)
  have all_ : ((rows P).map funds).sum≤∑a,extent P a := NativeOrdinaryExteriorRowWork.owned_budget P (extent P)
  have vertices : (∑a,NativeBranchAtomPrograms.vertices P a)≤n :=
    (NativeGroupedSlots.bucket_mass (fun x => some (NativeBranchDispatch.atom P x)) (List.finRange n)).trans_eq List.length_finRange
  rw [evaluate]
  refine all_.trans ?_
  simpa only [extent,←Finset.mul_sum] using Nat.mul_le_mul_left 4 vertices

theorem total : measured P (NativeOrdinaryTicketDispatch.stream P) initial_≤4*n := by
  have bound := prefix_ P (NativeOrdinaryTicketDispatch.stream P) initial_
  exact (Nat.le_add_right ..).trans (bound.trans (start P))

end UndirectedSSSP.NativeOrdinaryReadingTotal

import NativeOrdinaryEnvelopeBirth

/-! Boot and cross-atom emissions supply real inward seeds. The same terminal
archive can be reused by arbitrary original light-word queries. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryEnvelopeRoots
open scoped NNReal
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (rows)
open NativeOrdinaryDistributedAgenda (entry registered offsets)
open NativeOrdinaryDistributedSweep (Shared Memo)
open NativeOrdinaryOriginalBook (Book)
open NativeOrdinaryOutputAgenda (Runtime)
open NativeOrdinaryMailbox (Bank Deposit)
open NativeOrdinaryMailboxTrace (Trace)
open NativeOrdinaryPendingDeposits (Waiting)
open NativeBranchDispatch (atom)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {n m h : Nat} (P : Input n m h)
local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "I" => Fin (rows P).length
local notation "W" => Shared P×Book P
local notation "r" => entry P
local notation "ok" => registered P
local notation "C" => fun k : I => NativeOrdinaryWorldCalls.Call W (Memo P (r k) (ok k)) (r k).2.tail.length

open NativeOrdinaryMailAgenda (Event events segment owner before issued)
local notation "j" => fun (a : A) (k : I) => a.val-(offsets P).get k
local notation "step" => NativeOrdinaryOutputAgenda.visit P (NativeOrdinaryOutputAgenda.plans P) (offsets P)
local notation "st" => NativeOrdinaryPublishedLabels.prefix_ P
local notation "called" => fun (a : A) (k : I) (s : Runtime P) => NativeOrdinaryPublishedLabels.calls P
  (r k) (ok k) (j a k) (s.caches.read k) s.shared

local notation "kid" => fun (k : I) => Fin ((r k).2.tail.length+1)
local notation "rep" => fun (k : I) (i : kid k) => (NativeBranchPieceChildren.anchors P (r k)).get i
local notation "width" => fun (k : I) => (NativeBranchPieceScan.compile P (r k) (ok k)).width
local notation "frame" => fun (k : I) => NativeOrdinaryExteriorHistory.frame P (r k) (ok k)
local notation "dist" => NativeBranchDispatch.distance P
local notation "stream" => NativeOrdinaryTicketDispatch.stream P
local notation "raw" => NativeOrdinaryDistributedHistory.execute P

open NativeOrdinaryEnvelopeBirth (Captured)
local notation "smaller_" => fun (k : I) (y : Fin n) => ∀(i : kid k) (v : Fin n),atom P v=atom P (rep k i) →
  dist v<dist y → NativeOrdinaryPastOpenings.StartedBy P k i (dist v:ℝ)

theorem cross (past mid rest : List (A×Nat)) (a b : A) (l k : I) (i : kid k)
    (ticket : (past++(a,l.val)::mid)++(b,k.val)::rest=stream) (u : C l) (emits : u∈called a l (st past))
    (letter : Deposit P) (sent : letter∈issued P ⟨a,l,u⟩)
    (own : atom P letter.head=atom P (rep k i)) (tight : letter.price=dist letter.head)
    (listed : letter.head∈NativeBranchPieceCalendars.sites P (r k))
    (due : (frame k (j b k)).slice.Contains (dist letter.head:ℝ)) (smaller : smaller_ k letter.head) :
    Captured P k i letter.head := by
  let xs := (a,l.val)::mid
  let prev := past++xs
  have funded := NativeOrdinaryDepositFunding.later P past mid a l u emits letter sent
  have where_ : NativeBranchPieces.piece P letter.head=(r k).1 :=
    congrArg Prod.fst (NativeBranchPieceCalendars.matched P (ok k) listed).1
  rw [where_,tight] at funded
  obtain ⟨c,called_,who⟩ := NativeOrdinaryDueAdmissions.visiting P k prev rest b ticket i letter.head own due funded smaller
  have belongs : owner P (⟨b,k,c⟩ : Event P)=atom P letter.head := by
    change atom P (rep k c.memo.1)=atom P letter.head
    rw [who];exact own.symm
  obtain ⟨e,logged,at_,held⟩ := NativeOrdinaryMailPositions.accepted P past mid a b l k u c emits called_ letter sent belongs
  exact NativeOrdinaryEnvelopeBirth.located P past xs rest b k i ticket letter own tight listed due funded e logged at_ held

private theorem initial (past rest : List (A×Nat)) (b : A) (k : I) (i : kid k) (ticket : past++(b,k.val)::rest=stream)
    (letter : Deposit P) (own : atom P letter.head=atom P (rep k i))
    (tight : letter.price=dist letter.head) (listed : letter.head∈NativeBranchPieceCalendars.sites P (r k))
    (due : (frame k (j b k)).slice.Contains (dist letter.head:ℝ)) (smaller : smaller_ k letter.head) 
    (pending : Waiting P letter (st []).shared.1.mail.bank)
    (actual : ((raw past).shared.banks.read (r k).1).store.machine.key letter.head≤(dist letter.head:ℝ)) :
    Captured P k i letter.head := by
  let start := st []
  obtain ⟨c,visit,who⟩ := NativeOrdinaryDueAdmissions.visiting P k past rest b ticket i letter.head own due actual smaller
  let app := NativeOrdinaryMailPositions.inEvents P b k (st past) c visit
  have here : (⟨b,k,c⟩ : Event P)∈segment P (past++[(b,k.val)]) start := by
    rw [NativeOrdinaryMailPositions.joined]
    apply List.mem_append_right
    change _∈events P b k.val (st past)++[]
    simpa only [List.append_nil] using app
  obtain ⟨l,u,eq⟩ := List.append_of_mem here
  have trace := NativeOrdinaryMailAgenda.run P (past++[(b,k.val)]) start
  rw [eq] at trace
  have accepts : owner P (⟨b,k,c⟩ : Event P)=atom P letter.head := by
    change atom P (rep k c.memo.1)=_
    rw [who];exact own.symm
  have found := NativeOrdinaryMailboxTrace.byReceiver trace (Waiting P letter) (fun e => owner P e=atom P letter.head)
    (fun e was other => NativeOrdinaryPendingDeposits.next P letter (r e.packet) (ok e.packet) (j e.ticket e.packet)
       e.call.index e.call.memo e.call.before (.inl ⟨was,other⟩)) pending accepts
  obtain ⟨ls,e,rs,split,at_,held,_⟩ := found
  have early : e∈l++[⟨b,k,c⟩] := by rw [split];exact List.mem_append_right _ List.mem_cons_self
  have member : e∈segment P (past++[(b,k.val)]) start := by
    rw [eq]
    rcases List.mem_append.mp early with first|last
    · exact List.mem_append_left _ first
    · rw [List.mem_singleton.mp last];exact List.mem_append_right _ List.mem_cons_self
  exact NativeOrdinaryEnvelopeBirth.located P [] past rest b k i ticket letter own tight listed due actual e member at_ held

theorem boot (past rest : List (A×Nat)) (b : A) (k : I) (i : kid k) (ticket : past++(b,k.val)::rest=stream)
    (letter : Deposit P) (zeroSeed : letter∈NativeOrdinaryZeroIngress.deposits P) (own : atom P letter.head=atom P (rep k i))
    (tight : letter.price=dist letter.head) (listed : letter.head∈NativeBranchPieceCalendars.sites P (r k))
    (due : (frame k (j b k)).slice.Contains (dist letter.head:ℝ)) (smaller : smaller_ k letter.head) :
    Captured P k i letter.head := by
  let world := raw past
  let start := st []
  have pending : Waiting P letter start.shared.1.mail.bank :=
    NativeOrdinaryPendingDeposits.scatter P letter (NativeOrdinaryZeroIngress.deposits P) (NativeOrdinaryMailbox.start P) (.inr zeroSeed)
  have paid := NativeOrdinaryDepositFunding.batch P (NativeOrdinaryZeroIngress.deposits P) (NativeOrdinaryWorldBanks.initial P) letter zeroSeed
  let base := NativeOrdinaryDistributedAgenda.initial P (NativeOrdinaryDistributedAgenda.plans P)
  have progress := NativeOrdinaryDepositFunding.cheaper P base.shared.banks world.shared.banks
    (NativeOrdinaryWorldEffects.prefix_ P past base) letter.head
  have actual := progress.trans paid
  have zero := (NativeOrdinaryWorldEffects.reached P past (NativeBranchPieces.piece P letter.head) letter.head).1
  have piece : NativeBranchPieces.piece P letter.head=(r k).1 := congrArg Prod.fst (NativeBranchPieceCalendars.matched P (ok k) listed).1
  unfold NativeOrdinaryDepositFunding.excess at actual
  rw [zero,max_self,sub_zero,piece,tight] at actual
  exact initial P past rest b k i ticket letter own tight listed due smaller pending actual

theorem treeSeed (x : Fin n) : ∃letter∈NativeOrdinaryMailbox.seeds P,letter.head=x ∧ letter.price=NativeSmallBranchMetrics.length P x := by
  let named := fun v : Fin n => (⟨v,NativeSmallBranchMetrics.length P v,none,NativeOrdinaryZeroIngress.path P v⟩ : Deposit P)
  exact ⟨named x,List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩,rfl,rfl⟩

theorem tree (past rest : List (A×Nat)) (b : A) (k : I) (i : kid k) (ticket : past++(b,k.val)::rest=stream)
    (y : Fin n) (own : atom P y=atom P (rep k i)) (tight : NativeSmallBranchMetrics.length P y=dist y)
    (listed : y∈NativeBranchPieceCalendars.sites P (r k))
    (due : (frame k (j b k)).slice.Contains (dist y:ℝ)) (smaller : smaller_ k y) : Captured P k i y := by
  obtain ⟨letter,issued_,dst,value⟩ := treeSeed P y
  subst y
  have pending := NativeOrdinaryPendingDeposits.scatter P letter (NativeOrdinaryMailbox.seeds P) (NativeOrdinaryMailbox.empty P) (.inr issued_)
  have supplied := NativeOrdinaryPendingDeposits.scatter P letter (NativeOrdinaryZeroIngress.deposits P) (NativeOrdinaryMailbox.start P) (.inl pending)
  have funded := (NativeOrdinaryWorldEffects.reached P past (r k).1 letter.head).2
  rw [tight] at funded
  exact initial P past rest b k i ticket letter own (value.trans tight) listed due smaller supplied funded

theorem archived (k : I) (i : kid k) (y : Fin n) (own : atom P y=atom P (rep k i)) (captured : Captured P k i y)
    (book : NativeOrdinaryRetiredArchive.Archive P k i) :
    NativeOrdinaryLightWords.Reached P k i book (LocalCopies.native (NativeBranchAtomPrograms.index P (atom P (rep k i)) y) .inward) := by
  obtain ⟨past,a,rest,ticket,early,c,logged,target,price⟩ := captured
  exact NativeOrdinaryArchivedLetters.reached P k i past rest a ticket y own early c logged target price book

end UndirectedSSSP.NativeOrdinaryEnvelopeRoots

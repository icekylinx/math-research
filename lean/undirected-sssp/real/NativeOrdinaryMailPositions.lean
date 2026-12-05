import NativeOrdinaryMailOwners

/-! Locate an accepted envelope on the concrete ticket prefix, retaining the
precise callback and its input world. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryMailPositions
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

theorem snoc (past : List (A×Nat)) (a : A) (t : Nat) : st (past++[(a,t)])=step a t (st past) := by
  simp [NativeOrdinaryPublishedLabels.prefix_,List.foldl_append]

theorem placed (past xs : List (A×Nat)) (e : Event P) (mem : e∈segment P xs (st past)) :
    ∃l u,xs=l++(e.ticket,e.packet.val)::u ∧ e.call∈called e.ticket e.packet (st (past++l)) := by
  induction xs generalizing past with
  | nil => cases mem
  | cons z xs ih =>
    obtain ⟨a,t⟩ := z
    rcases List.mem_append.mp mem with first|tail
    · by_cases bound : t<(rows P).length
      · let k : I := ⟨t,bound⟩
        simp only [events,dif_pos bound] at first
        obtain ⟨c,hit,rfl⟩ := List.mem_map.mp first
        exact ⟨[],xs,rfl,by simpa only [List.append_nil] using hit⟩
      · simp [events,bound] at first
    · rw [←snoc P past a t] at tail
      obtain ⟨l,u,parts,hit⟩ := ih (past++[(a,t)]) tail
      exact ⟨(a,t)::l,u,congrArg (List.cons (a,t)) parts,by simpa only [List.append_assoc,List.singleton_append] using hit⟩

theorem joined (xs ys : List (A×Nat)) (s : Runtime P) :
    segment P (xs++ys) s=segment P xs s++segment P ys (xs.foldl (fun st z => step z.1 z.2 st) s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons q xs ih =>
    obtain ⟨a,t⟩ := q
    simp only [List.cons_append,segment,List.foldl_cons,ih,List.append_assoc]

theorem inEvents (a : A) (k : I) (s : Runtime P) (c : C k) (logged : c∈called a k s) :
    (⟨a,k,c⟩ : Event P)∈events P a k.val s := by
  unfold events
  rw [dif_pos k.isLt]
  exact List.mem_map.mpr ⟨c,logged,rfl⟩

theorem accepted (past mid : List (A×Nat)) (a b : A) (l k : I)
    (u : C l) (c : C k) (emits : u∈called a l (st past)) (recv : c∈called b k (st (past++(a,l.val)::mid)))
    (letter : Deposit P) (sent : letter∈issued P ⟨a,l,u⟩) (at_ : owner P ⟨b,k,c⟩=atom P letter.head) :
    ∃e∈segment P (((a,l.val)::mid)++[(b,k.val)]) (st past),owner P e=atom P letter.head ∧ Waiting P letter (before P e) := by
  let start := st past
  let xs := (a,l.val)::mid
  let stop := xs.foldl (fun st z => step z.1 z.2 st) start
  have moved : stop=st (past++xs) := by simp [stop,start,NativeOrdinaryPublishedLabels.prefix_,List.foldl_append]
  let emitter : Event P := ⟨a,l,u⟩
  let receiver : Event P := ⟨b,k,c⟩
  have startHere : emitter∈segment P xs start := List.mem_append_left _ (inEvents P a l start u emits)
  have endHere : receiver∈events P b k.val stop := inEvents P b k stop c (moved.symm ▸ recv)
  obtain ⟨pre,middle,first⟩ := List.append_of_mem startHere
  obtain ⟨end_,aft,last⟩ := List.append_of_mem endHere
  let t := NativeOrdinaryMailboxTrace.append (NativeOrdinaryMailAgenda.run P xs start) (NativeOrdinaryMailAgenda.tick P b k.val stop)
  have order : segment P xs start++events P b k.val stop=pre++emitter::((middle++end_)++receiver::aft) := by
    rw [first,last];simp only [List.append_assoc,List.cons_append]
  obtain ⟨left,actual,right,where_,own,received,_⟩ := NativeOrdinaryMailAgenda.acceptedBy P t letter pre emitter
    (middle++end_) receiver aft order sent at_
  have part : actual∈(middle++end_)++[receiver] := by rw [where_];exact List.mem_append_right _ List.mem_cons_self
  refine ⟨actual,?_,own,received⟩
  rw [joined]
  change actual∈segment P xs start++(events P b k.val stop++[])
  rw [List.append_nil,order]
  apply List.mem_append_right
  apply List.mem_cons_of_mem
  rcases List.mem_append.mp part with prior|last_
  · exact List.mem_append_left _ prior
  · exact List.mem_append_right _ ((List.mem_singleton.mp last_).symm ▸ List.mem_cons_self)

end UndirectedSSSP.NativeOrdinaryMailPositions

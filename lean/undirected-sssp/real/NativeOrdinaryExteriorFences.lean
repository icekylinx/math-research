import NativeOrdinaryWorldVacancy
import NativeCappedPartitionStep

/-! Track the actual fences installed in each shared exterior split bank. All partition cuts originate at a stored packet or an actually selected child range. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinaryExteriorFences
open NativeSmallBranchInput (Input)
open NativeBranchPieceCalendars (Packet rows)
open NativeBranchPieces (Piece)
open NativeOrdinaryWorldBanks (Banks Physical)
open NativeColdIntervals (Range)
open NativeOrdinaryDistributedSweep (Shared Memo Cache)
open NativeOrdinaryWorldSweep (Acc sweep)
open NativeOrdinaryDistributedAgenda (Runtime entry registered plans offsets)
local instance : NativeCuts.Clock ℝ := ProxyCalendar.realClock
set_option quotPrecheck false
set_option maxHeartbeats 1100000
variable {n m h : Nat} (P : Input n m h)
local notation "H" => NativeBranchPieceAccess.height P
local notation "slots" => NativeBranchPieceAccess.handles P
local notation "extent" => NativeOrdinaryWorldBanks.scope P (NativeBranchPieceAccess.region P)
local notation "bounds" => fun (r : Packet P) => (NativeBranchPieceAccess.directory P r).bounds

def ends (u : Range k) := (u.first.val,u.last.val)

def Licensed (a : Piece P) (u : Range (H a)) := ∃r∈rows P,r.1=a ∧
  (ends (extent r)=ends u ∨ ∃i,ends ((bounds r).get i)=ends u)

def cuts (rs : List (Range k)) : NativeSplitBlocks.Index k→Prop :=
  rs.foldl NativeColdIntervals.after (fun _ => False)

def Stored (a : Piece P) (s : Physical P a) := ∃rs : List (Range (H a)),
  (∀u∈rs,Licensed P a u) ∧ NativeColdOffers.Synced (slots a) s.store ∧ NativeSplitInvariant.Correct 3 (H a) s.store.bank (cuts rs)

def Good (b : Banks P) := ∀a,Stored P a (b.read a)

theorem written (b : Banks P) (a : Piece P) (s : Physical P a) (ready : Stored P a s) (old : Good P b) :
    Good P (b.write a s) := by
  intro z
  by_cases same : a=z
  · subst z; rwa [NativeOrdinaryWorldBanks.written]
  · rw [NativeOrdinaryWorldBanks.other _ _ _ _ same]; exact old _

private theorem divided (b : Banks P) (r : Packet P) (present : r∈rows P) (old : Good P b) :
    Good P (NativeOrdinaryWorldBanks.divide P (NativeBranchPieceAccess.region P) b r) := by
  apply written P _ _ _ _ old
  obtain ⟨rs,law,sync,ok⟩ := old r.1
  obtain ⟨next,changed⟩ := NativeColdIntervals.actual sync ok (extent r)
  refine ⟨rs++[extent r],?_,next,?_⟩
  · intro u listed
    rcases List.mem_append.mp listed with prior|new_
    · exact law _ prior
    · obtain rfl := List.mem_singleton.mp new_
      exact ⟨r,present,rfl,.inl rfl⟩
  · simpa only [cuts,List.foldl_append,List.foldl_cons,List.foldl_nil] using changed

theorem initial : Good P (NativeOrdinaryWorldBanks.initial P) := by
  have mounted : Good P (NativeOrdinaryWorldBanks.mounted P) := by
    intro a
    simp only [NativeOrdinaryWorldBanks.mounted,NativeOrdinaryWorldBanks.prepared]
    exact ⟨[],by simp,(NativeColdPhysical.first _ _).2⟩
  have fold (xs : List (Packet P)) (b : Banks P) (known : ∀r∈xs,r∈rows P) (old : Good P b) :
      Good P (xs.foldl (NativeOrdinaryWorldBanks.divide P (NativeBranchPieceAccess.region P)) b) := by
    induction xs generalizing b with
    | nil => exact old
    | cons r xs ih =>
      exact ih _ (fun t mem => known t (List.mem_cons_of_mem _ mem)) (divided P b r (known r List.mem_cons_self) old)
  exact fold _ _ (fun _ h => h) mounted

theorem offered (z : NativeOrdinaryMailbox.Deposit P) (bins : Banks P) (old : Good P bins) :
    Good P (NativeOrdinaryWorldBanks.offer P z bins) := by
  intro a
  by_cases same : NativeBranchPieces.piece P z.head=a
  · subst a
    rw [NativeOrdinaryWorldBanks.decreased]
    obtain ⟨rs,law,sync,ok⟩ := old (NativeBranchPieces.piece P z.head)
    refine ⟨rs,law,?_⟩
    apply NativeColdOffers.current <;> assumption
  · rw [NativeOrdinaryWorldBanks.apart _ _ _ _ same];exact old _

theorem deposits (ds : List (NativeOrdinaryMailbox.Deposit P)) (b : Banks P) (old : Good P b) :
    Good P (ds.foldl (fun st z => NativeOrdinaryWorldBanks.offer P z st) b) := by
  induction ds generalizing b with
  | nil => exact old
  | cons d ds ih => exact ih _ (offered P d b old)

theorem boot : Good P (NativeOrdinaryDistributedSweep.boot P).banks := deposits P _ _ (initial P)

variable (r : Packet P) (saved : r∈rows P)
local notation "plan" => NativeBranchPieceScan.compile P r saved
local notation "d" => NativeOrdinaryDistributedSweep.driver P r saved
local notation "op" => NativeOrdinaryDistributedSweep.compile P r saved
local notation "frame" => NativeOrdinaryExteriorHistory.frame P r saved

theorem probe (j : Nat) (area : Range (H r.1)) (bits : Vector Bool (r.2.tail.length+1)) (world : Shared P) (old : Good P world.banks) :
    Good P ((d j).probe area bits world).1.banks := by
  apply written P _ _ _ _ old
  obtain ⟨rs,law,sync,ok⟩ := old r.1
  let s := world.banks.read r.1
  let select_ := NativeColdForce.step (plan).slots #[] (plan).gaps (plan).child (frame j) area bits s
  have tape : (plan).slots=slots r.1 := NativeOrdinaryWorldBanks.prepared (NativeBranchPieceAccess.handles P) r.1
  have sync_ : NativeColdOffers.Synced (plan).slots s.store := tape ▸ sync
  obtain ⟨aligned,corr⟩ := NativeCappedPartitionStep.formed (plan).slots #[] (plan).gaps (plan).child (frame j) area bits s sync_ ok
  change NativeSplitInvariant.Correct 3 _ select_.physical.store.bank (NativeColdPivot.mask (cuts rs) (plan).child select_.pivot) at corr
  change Stored P r.1 select_.physical
  have aligned' : NativeColdOffers.Synced (slots r.1) select_.physical.store := by
    rw [←tape];exact aligned
  cases eq : select_.pivot with
  | none =>
    rw [eq] at corr
    exact ⟨rs,law,aligned',corr⟩
  | some choice =>
    rw [eq] at corr
    let u := (plan).child.bounds.get choice.index
    refine ⟨rs++[u],?_,aligned',?_⟩
    · intro v mem
      rcases List.mem_append.mp mem with hr|hv
      · exact law _ hr
      · obtain rfl := List.mem_singleton.mp hv
        exact ⟨r,saved,rfl,.inr ⟨choice.index,rfl⟩⟩
    · simpa only [cuts,List.foldl_append,List.foldl_cons,List.foldl_nil,NativeColdPivot.mask] using corr

theorem visit (j : Nat) (i : Fin (r.2.tail.length+1)) (mem : Memo P r saved) (w : Shared P)
    (old : Good P w.banks) : Good P ((d j).visit i mem w).1.banks := deposits P _ _ old

theorem tick (j : Nat) (cache : Cache P r saved) (w : Shared P) (old : Good P w.banks) :
    Good P (((op).tick j cache w).2.banks) := by
  let rel := fun (a b : Shared P) => Good P a.banks → Good P b.banks
  let acc : Acc (Shared P) (Memo P r saved) (H r.1) _ := ⟨w,cache.opened,[],0,0,0,0⟩
  let done_ := sweep (d j) cache.items acc
  have across : rel w done_.state := NativeOrdinaryWorldEffects.swept (d j) rel (fun _ => id)
    (fun u v => v ∘ u) (probe P r saved j) (visit P r saved j) cache.items acc
  let b := done_.state.banks
  let paid := NativeColdProgram.fee (b.read r.1) (1+cache.items.length+done_.served+done_.reverse.reverse.length)
  exact written P b r.1 paid (across old r.1) (across old)

local notation "A" => Fin (NativeBranchAgenda.rows (NativeBranchCalendarGeometry.ofInput P)).length
local notation "I" => Fin (rows P).length
local notation "st" => NativeOrdinaryDistributedHistory.execute P
local notation "one" => NativeOrdinaryDistributedAgenda.visit P (plans P) (offsets P)
theorem ticket (a : A) (t : Nat) (s : Runtime P) (old : Good P s.shared.banks) :
    Good P (one a t s).shared.banks := by
  unfold NativeOrdinaryDistributedAgenda.visit
  split
  next inside =>
    let k : I := ⟨t,inside⟩
    have found : (plans P).read k=NativeOrdinaryDistributedSweep.compile P (entry P k) (registered P k) := NativeOrdinaryWorldBanks.prepared _ k
    dsimp only;rw [found]
    exact tick P _ _ _ _ _ old
  next => exact old

theorem current (past : List (A×Nat)) : Good P (st past).shared.banks := by
  induction past using List.reverseRecOn with
  | nil => exact boot P
  | append_singleton xs z ih =>
    obtain ⟨a,t⟩ := z
    simpa only [NativeOrdinaryDistributedHistory.execute,List.foldl_append,List.foldl_cons,List.foldl_nil] using ticket P a t (st xs) ih

end UndirectedSSSP.NativeOrdinaryExteriorFences

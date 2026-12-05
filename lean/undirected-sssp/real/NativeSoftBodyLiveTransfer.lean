import NativeSoftBodyOnlineOwner
import NativeSoftBodyOpenOccurrence
import NativeSoftBodyFusedDonor

/-! The body owner table is updated on arrival, before the physical stale
handle is erased. Each transfer consults the actual fine-LCA reading of
its own callback, including the price of a late decrease. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyLiveTransfer
open HandledHeap (Site)
open NativeSoftBodyOnlineOwner (Target Vote transfer send)
open NativeSoftBodyOpenOccurrence (Session)
open NativeBodyDonors (World)
open NativeOwnerLedger (Interval)
open NativeCuts (Cut)
open NativeCutTable (Face)

structure Test where
  directory : Array Nat
  frames : Array Face
  whereAt : Nat

def Test.admits (compare : DecidableLE ℝ) (src : NativeSoftBodyEulerQueries.Index)
    (slots : Vector Nat n) (a : Test) (i : Site n) (value : ℝ) :=
  NativeSoftBodyFusedDonor.fine compare src a.directory a.frames a.whereAt (slots.get i) value

structure Active (n m : Nat) where
  local_ : Session n ℝ
  owner : NativeSoftBodyOnlineOwner.State n m
  raw : Nat

def target (s : World n m ℝ) (i : Site m) (region : Interval) : Target :=
  ⟨(s.donors.bins.get i).parent,s.counts.size,region⟩

def rule (cut : Cut ℝ) : ℝ → Bool :=
  if cut.closed then fun v => decide (v≤cut.endpoint) else fun v => decide (v<cut.endpoint)

def start (s : World n m ℝ) (i : Site m) (cut : Cut ℝ) (region : Interval) (ready : Site n → ℝ → Bool) : Active n m :=
  let bin := s.donors.bins.get i
  let local_ := NativeSoftBodyOpenOccurrence.begin_ bin (rule cut)
  let state : NativeSoftBodyOnlineOwner.State n m := ⟨s.routes,s.donors.position,0,bin.marks⟩
  let votes := local_.first.map fun x => (x,(bin.donor.key.get x).any (ready x))
  ⟨local_,send (target s i region) state votes,0⟩

structure Change (n m : Nat) where
  state : Active n m
  moved : Option (Vote n)
  detach : Bool

def lower (t : Target) (s : Active n m) (x : Site n) (k : ℝ) (ready : Site n → ℝ → Bool) : Change n m :=
  let out := NativeSoftBodyOpenOccurrence.offer s.local_ x k
  let vote := out.moved.map fun (i,z) => (i,ready i z)
  let owner := vote.elim s.owner (transfer t s.owner)
  ⟨⟨out.session,owner,s.raw+1⟩,vote,out.detach⟩

structure Offer (n : Nat) where
  ticket : Site n
  price : ℝ
  check : Site n → ℝ → Bool

def feed (t : Target) (s : Active n m) : List (Offer n) → Active n m
  | [] => s
  | a::xs => feed t (lower t s a.ticket a.price a.check).state xs

private def receipts (t : Target) (s : Active n m) : List (Offer n) → List (Vote n)
  | [] => []
  | a::xs =>
    let out := lower t s a.ticket a.price a.check
    out.moved.toList++receipts t out.state xs

def raw (xs : List (Offer n)) := xs.map fun a => (a.ticket,a.price)

theorem feed_spec (t : Target) (s : Active n m) (xs : List (Offer n)) :
    let out := feed t s xs
    let log_ := receipts t s xs
    let journal := HeapDonorOccurrence.updates s.local_.admit s.local_.opened (raw xs)
    out.local_=NativeSoftBodyOpenOccurrence.feed s.local_ (raw xs) ∧
    out.owner=send t s.owner log_ ∧ out.raw=s.raw+xs.length ∧ log_.map Prod.fst=journal.moves.map Prod.fst := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl,(Nat.add_zero _).symm,rfl⟩
  | cons a xs ih =>
    let one := lower t s a.ticket a.price a.check
    obtain ⟨local_,owners,count,mid⟩ := ih one.state
    refine ⟨local_,?_,?_,?_⟩
    · change (feed t one.state xs).owner=send t s.owner (one.moved.toList++receipts t one.state xs)
      rw [owners,NativeSoftBodyOnlineOwner.pause]
      congr 1
      cases h : (NativeSoftBodyOpenOccurrence.offer s.local_ a.ticket a.price).moved <;> simp [one,lower,h,send]
    · change (feed t one.state xs).raw=s.raw+(a::xs).length
      rw [count]
      change s.raw+1+xs.length=_
      simp;omega
    · change (one.moved.toList++receipts t one.state xs).map Prod.fst=
        (HeapDonorOccurrence.updates s.local_.admit s.local_.opened ((a.ticket,a.price)::raw xs)).moves.map Prod.fst
      simp only [List.map_append,HeapDonorOccurrence.updates,mid]
      congr 1
      cases h : (HeapDonorOccurrence.offer s.local_.admit s.local_.opened a.ticket a.price).moved <;>
        simp [one,lower,NativeSoftBodyOpenOccurrence.offer,h]

/-- Close the donor from the returned local cursor and already updated
owner/position words. The accumulated child count can be appended directly. -/
def finish (s : World n m ℝ) (i : Site m) (region : Interval) (a : Active n m) : NativeBodyDonors.Output n m ℝ :=
  let r := NativeSoftBodyOpenOccurrence.expire a.local_
  let bin := s.donors.bins.get i
  let fresh := {bin with donor:=r.final.donor,marks:=r.final.marks,count:=bin.count-r.released.length}
  let h := (target s i region).hook a.owner.flags.get r.released
  let restore := if r.released.isEmpty then 0 else (NativeOwnerCounts.lookup s.counts bin.parent).log2+1
  ⟨⟨a.owner.routes,⟨NativeDonorBank.set s.donors.bins i fresh,a.owner.position⟩,s.counts.push a.owner.children⟩,
    [h],r.work+8*r.released.length+1,a.raw,r.released.length,0,restore⟩

theorem checked (s : World n m ℝ) (good : NativeBodyDonors.Good s) (i : Site m) (cut : Cut ℝ) (region : Interval)
    (ready : Site n → ℝ → Bool) (xs : List (Offer n)) :
    let a := feed (target s i region) (start s i cut region ready) xs
    NativeBodyDonors.Checked s (finish s i region a) 1 := by
  let t := target s i region
  let b := s.donors.bins.get i
  let init := start s i cut region ready
  let first := NativeSoftBodyOpenOccurrence.begin_ b (rule cut)
  let before : NativeSoftBodyOnlineOwner.State n m := ⟨s.routes,s.donors.position,0,b.marks⟩
  let votes := first.first.map fun x => (x,(b.donor.key.get x).any (ready x))
  let a := feed t init xs
  let log_ := votes++receipts t init xs
  obtain ⟨opened,owners,count,journal⟩ := feed_spec t init xs
  have decided : a.owner=send t before log_ := by
    rw [show a.owner=send t init.owner (receipts t init xs) from owners,NativeSoftBodyOnlineOwner.pause]
    rfl
  have closed : NativeSoftBodyOpenOccurrence.expire a.local_=HeapDonorOccurrence.run b.count b.donor (rule cut) b.marks (raw xs) := by
    rw [show a.local_=NativeSoftBodyOpenOccurrence.feed first (raw xs) from opened]
    exact NativeSoftBodyOpenOccurrence.matched b (rule cut) _
  let final := NativeSoftBodyOpenOccurrence.expire a.local_
  have names : log_.map Prod.fst=final.released := by
    simp only [log_,votes,List.map_append,List.map_map,Function.comp_def]
    rw [journal]
    change _=HeapDonorOccurrence.Run.released (NativeSoftBodyOpenOccurrence.expire a.local_)
    rw [closed];simp [HeapDonorOccurrence.Run.released,HeapDonorOccurrence.run,init,start,first,NativeSoftBodyOpenOccurrence.begin_,b]
  have down : HeapThresholdReport.Downward (rule cut) := by
    cases h : cut.closed
    · simpa [rule,h] using HeapThresholdDrain.open_cut cut.endpoint
    · simpa [rule,h] using HeapThresholdDrain.closed_cut cut.endpoint
  have facts := HeapDonorOccurrence.run_account (good.bank.local_ i).valid (good.bank.local_ i).cert down b.count
    (good.bank.local_ i).count.le b.marks (good.bank.local_ i).free (raw xs)
  have unique : (log_.map Prod.fst).Nodup := by rw [names];change (NativeSoftBodyOpenOccurrence.expire a.local_).released.Nodup;rw [closed];exact facts.1
  have accounting := NativeSoftBodyOnlineOwner.reconciled t before log_ unique
  rw [←decided,names] at accounting
  obtain ⟨actual,pos,number⟩ := accounting
  let evt := NativeBodyDonors.Event.occurrence i cut.endpoint cut.closed (raw xs) region a.owner.flags.get
  have eq : finish s i region a=NativeBodyDonors.step s evt := by
    unfold NativeBodyDonors.step finish
    dsimp only [evt,t] at *
    dsimp only [final] at actual pos number
    rw [actual,pos,number,closed]
    simp only [before,Nat.zero_add]
    have actualRaw : a.raw=xs.length := by change a.raw=0+xs.length at count; simpa only [Nat.zero_add] using count
    rw [actualRaw]
    simp only [raw,List.length_map]
    rfl
  change NativeBodyDonors.Checked s (finish s i region a) 1
  rw [eq]
  exact NativeBodyDonors.step_checked s good evt

end UndirectedSSSP.NativeSoftBodyLiveTransfer

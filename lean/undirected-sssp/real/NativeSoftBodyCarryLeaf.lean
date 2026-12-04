import NativeSoftBodyTransaction
import NativeCappedIndexedJob

/-! Each selected physical leaf runs its own scoped indexed transaction.
The resulting raw store and per-body pending bank return to the caller
through every retained child and continue into the next physical root. -/
noncomputable section
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeSoftBodyCarryLeaf
open scoped NNReal
open NativeCappedAuxSweep (Context Action Log log issued)
open NativeSoftBodyTransaction (Carry Valid transact)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeColdProgram (Program Window fresh)
open NativeClockGaps (Anchors)
open NativeSplitBlocks (Index)
open NativePhysicalCalendar (Addressing)
open IndexedPassiveRetirement (TicketOrder)
open OriginalOutput (Graph)
open MarkTree (Site)
open PhysicalBusiness (GraphRows)
variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T→V}
variable (addr : IndexedPassiveRetirement.Addressing T n) (owner : Fin n→Option (Fin b))
def context : Context (Log A T full) (Carry n b) := ⟨fun _ => True,fun pair store => Valid addr owner pair.2 store⟩

variable (slots : Handles A h) (loc : Addressing A T full)
variable (family : Site full→GraphRows G point) (body : Site full→Option (Fin b))
variable (order : Site full→TicketOrder T) (ordered : ∀x,(order x).entries.toList=(family x).tickets)
variable (w : (x : Site full)→IndexedNativeCalendar.Dispatch loc.ports (family x) rc rr)

def apply (x : Site full) (cuts : Site full→NativeCuts.Cut ℝ) (a : A) (z : ℝ) (s : State A T full h) (carry : Carry n b) :=
  let res := transact addr owner (w x) (order x) (body x) (NativePhysicalCalendar.cutsFor loc cuts) a z s.store.machine.body carry
  let f := ClosedPhysicalRoot.event loc.ports a z s.store.machine.body.next
  let snap := res.book.samples.headD (f,s.store.machine.body.physical)
  let warm := {s.store with machine:={s.store.machine with body:=res.book,finished:=fun k => k==a || s.store.machine.finished k}}
  ((⟨res.offers.foldl (NativeColdOffers.deliver slots) warm,⟨a,⟨snap.1,x,cuts⟩,s.store.machine.body.physical,snap.2⟩::s.samples⟩ : State A T full h), res.carry)

include ordered in
def commit (x : Site full) (cuts : Site full→NativeCuts.Cut ℝ) (a : A) (z : ℝ) (s : State A T full h) :
    Action (context addr owner) (log s) log (NativeColdPhysical.callback slots loc (family x) x a cuts
      (ClosedPhysicalRoot.event loc.ports a z s.store.machine.body.next) s) := by
  let f := ClosedPhysicalRoot.event loc.ports a z s.store.machine.body.next
  let ref := NativeColdPhysical.callback slots loc (family x) x a cuts f s
  refine ⟨apply addr owner slots loc family body order w x cuts a z s,id,?_⟩
  intro carry ready _
  let res := transact addr owner (w x) (order x) (body x) (NativePhysicalCalendar.cutsFor loc cuts) a z s.store.machine.body carry
  have worked := NativeSoftBodyTransaction.actual addr owner (w x) (order x) (ordered x) (body x)
    (NativePhysicalCalendar.cutsFor loc cuts) a z s.store.machine.body carry ready
  let pack (tx : ClosedPhysicalRoot.Book A T × List (WindowExhaustion.Offer A)) : State A T full h :=
    let snap := tx.1.samples.headD (f,s.store.machine.body.physical)
    let warm := {s.store with machine:={s.store.machine with body:=tx.1,finished:=fun k => k==a || s.store.machine.finished k}}
    ⟨tx.2.foldl (NativeColdOffers.deliver slots) warm,⟨a,⟨snap.1,x,cuts⟩,s.store.machine.body.physical,snap.2⟩::s.samples⟩
  have same : (apply addr owner slots loc family body order w x cuts a z s carry).1=ref := congrArg pack worked.1
  refine ⟨same,?_⟩
  have book := NativePhysicalCalendar.act_book loc (family x) x a cuts f (NativeColdPhysical.physical s)
  rw [←NativeCappedKeyDrops.callback slots loc (family x)] at book
  have physical : res.book=ref.store.machine.body := (congrArg Prod.fst worked.1).trans book.symm
  change Valid addr owner ref.store.machine.body res.carry
  rw [←physical];exact worked.2

def visitor : NativeCappedKernel.Visitor A T full h := fun x => NativeCappedKernel.callback slots loc (family x) x

include ordered in
def leaf : NativeSoftBodyAuxProgram.Leaf (visitor slots loc family) (context addr owner) := by
  intro bit win pos s
  let x := pos.native.embed (.vertex bit)
  let cuts := pos.native.lift (fun _ => win.2.hi)
  let state := NativeColdProgram.fee s 1
  change Action _ (log s) issued (NativeColdObservation.visit slots loc (family x) x win.2 cuts state)
  unfold NativeColdObservation.visit
  cases loc.handle x with
  | none => exact NativeCappedAuxSweep.pure issued (state,none)
  | some a =>
    dsimp only
    split
    · exact NativeCappedAuxSweep.pure issued (state,none)
    · cases NativeColdObservation.selected win.2 (state.store.machine.key a) with
      | none => exact NativeCappedAuxSweep.pure issued (state,some ())
      | some z =>
        exact NativeCappedAuxSweep.map (commit addr owner slots loc family body order ordered w x cuts a z state)
          issued (fun v => (v,none)) (fun _ => rfl)

variable (leaders : Array (Index h))
include ordered in
def root (p : Program G pts h k full) (lo : ℝ) (hi : NativeCuts.Cut ℝ) (s : State A T full h) :=
  NativeSoftBodyAuxProgram.run slots leaders (visitor slots loc family) (leaf addr owner slots loc family body order ordered w)
    k p ⟨none,.root lo hi⟩ (NativeCappedPatchedPaths.origin full) (fresh k p lo) s

end UndirectedSSSP.NativeSoftBodyCarryLeaf

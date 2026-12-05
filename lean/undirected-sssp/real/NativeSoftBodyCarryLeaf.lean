import NativeSoftBodyFusedTraversal
import NativeSoftBodyCallbackInvariant
import NativeSoftBodyFrontierTransaction
import NativeCappedIndexedJob

/-! Each selected physical leaf runs its own scoped indexed transaction.
The resulting raw store and per-body pending bank return to the caller
through every retained child and continue into the next physical root. -/
noncomputable section
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeSoftBodyCarryLeaf
open scoped NNReal
open NativeCappedAuxSweep (Context Action Log log issued)
open NativeSoftBodyFrontierTransaction (Carry Valid transact Scope)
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
variable (home : Fin n→Nat) (degree : T→Nat)
def context : Context (Log A T full) (Carry n b) := ⟨fun _ => True,fun pair store => Valid addr owner home degree pair.2 store⟩

variable (slots : Handles A h) (loc : Addressing A T full)
variable (family : Site full→GraphRows G point) (body : Site full→Option (Fin b))
variable (order : Site full→TicketOrder T) (ordered : ∀x,(order x).entries.toList=(family x).tickets)
variable (widths : ∀x t,degree t=((family x).internal t).length)
variable (pages : (x : Site full) → NativeSoftBodyReadyHeap.Heap (order x))
variable (empty : ∀x,NativeSoftBodyHeapClosure.Empty (order x) (pages x))
variable (assigned : ∀x,Scope addr owner (order x) (body x))
variable (narrow : ∀x t,((order x).positions t).length≤1) (mono : ∀t,Monotone (loc.ports.adjust t))
variable (rooted : ∀t,home (addr.slot t)≤loc.ports.ticketRoot t)
variable (w : (x : Site full)→IndexedNativeCalendar.Dispatch loc.ports (family x) rc rr)

def apply (x : Site full) (cuts : Site full→NativeCuts.Cut ℝ) (cutAt : A→NativeCuts.Cut ℝ) (a : A) (z : ℝ) (s : State A T full h) (carry : Carry n b) :=
  let res := transact addr owner home (w x) (order x) (pages x) (body x) cutAt a z s.store.machine.body carry
  let f := ClosedPhysicalRoot.event loc.ports a z s.store.machine.body.next
  let snap := res.book.samples.headD (f,s.store.machine.body.physical)
  let warm := {s.store with machine:={s.store.machine with body:=res.book,finished:=fun k => k==a || s.store.machine.finished k}}
  ((⟨res.offers.foldl (NativeColdOffers.deliver slots) warm,⟨a,⟨snap.1,x,cuts⟩,s.store.machine.body.physical,snap.2⟩::s.samples⟩ : State A T full h), res.carry)

include ordered widths empty assigned narrow mono rooted in
def commit (x : Site full) (cuts : Site full→NativeCuts.Cut ℝ) (cutAt : A→NativeCuts.Cut ℝ)
    (priced : cutAt=NativePhysicalCalendar.cutsFor loc cuts) (a : A) (z : ℝ) (s : State A T full h) :
    Action (context addr owner home degree) (log s) log (NativeColdPhysical.callback slots loc (family x) x a cuts
      (ClosedPhysicalRoot.event loc.ports a z s.store.machine.body.next) s) := by
  let f := ClosedPhysicalRoot.event loc.ports a z s.store.machine.body.next
  let ref := NativeColdPhysical.callback slots loc (family x) x a cuts f s
  refine ⟨apply addr owner home slots loc family body order pages w x cuts cutAt a z s,id,?_⟩
  subst cutAt
  intro carry ready _
  let res := transact addr owner home (w x) (order x) (pages x) (body x) (NativePhysicalCalendar.cutsFor loc cuts) a z s.store.machine.body carry
  have worked := NativeSoftBodyFrontierTransaction.actual addr owner home degree (w x) (widths x) rooted (order x) (pages x) (empty x) (ordered x) (body x) (assigned x) (narrow x) mono
    (NativePhysicalCalendar.cutsFor loc cuts) a z s.store.machine.body carry ready
  let pack (tx : ClosedPhysicalRoot.Book A T × List (WindowExhaustion.Offer A)) : State A T full h :=
    let snap := tx.1.samples.headD (f,s.store.machine.body.physical)
    let warm := {s.store with machine:={s.store.machine with body:=tx.1,finished:=fun k => k==a || s.store.machine.finished k}}
    ⟨tx.2.foldl (NativeColdOffers.deliver slots) warm,⟨a,⟨snap.1,x,cuts⟩,s.store.machine.body.physical,snap.2⟩::s.samples⟩
  have same : (apply addr owner home slots loc family body order pages w x cuts (NativePhysicalCalendar.cutsFor loc cuts) a z s carry).1=ref := congrArg pack worked.1
  refine ⟨same,?_⟩
  have book := NativePhysicalCalendar.act_book loc (family x) x a cuts f (NativeColdPhysical.physical s)
  rw [←NativeCappedKeyDrops.callback slots loc (family x)] at book
  have physical : res.book=ref.store.machine.body := (congrArg Prod.fst worked.1).trans book.symm
  change Valid addr owner home degree ref.store.machine.body res.carry
  rw [←physical];exact worked.2

def visitor : NativeCappedKernel.Visitor A T full h := fun x => NativeCappedKernel.callback slots loc (family x) x

variable (src : NativeSoftBodyActiveFrames.Source full) (ordinal : A→Nat) (ranked : ∀a,ordinal a=OrderedCuts.rank (loc.address a))

include ordered widths empty assigned narrow mono rooted in
def leaf : NativeSoftBodyAuxProgram.Leaf (visitor slots loc family) (context addr owner home degree) := by
  intro bit win pos path s
  let x := pos.native.embed (.vertex bit)
  let snapshot := NativeSoftBodyActiveFrames.observe pos win.2.hi
  let cuts := fun (target : Site full) => NativeSoftBodyActiveFrames.read src.index snapshot (NativeClockLCA.offset target) win.2.hi
  let cutAt := fun a => NativeSoftBodyActiveFrames.read src.index snapshot (NativeSoftBodyEulerQueries.leaf src.index (ordinal a)).ownerSlot win.2.hi
  have priced : cutAt=NativePhysicalCalendar.cutsFor loc cuts := by
    funext a
    simp only [cutAt,cuts,NativePhysicalCalendar.cutsFor,ranked,src.exact,NativeSoftBodyEulerQueries.leaf_offset]
  have read : cuts=pos.native.lift (fun _ => win.2.hi) := funext (NativeSoftBodyActiveFrames.actual src pos win.2.hi)
  let state := NativeColdProgram.fee s 1
  change Action _ (log s) issued (NativeColdObservation.visit slots loc (family x) x win.2 (pos.native.lift _) state)
  rw [←read]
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
        exact NativeCappedAuxSweep.map (commit addr owner home degree slots loc family body order ordered widths pages empty assigned narrow mono rooted w x cuts cutAt priced a z state)
          issued (fun v => (v,none)) (fun _ => rfl)

variable (leaders : Array (Index h))
include ordered widths empty assigned narrow mono rooted in
def root (p : Program G pts h k full) (lo : ℝ) (hi : NativeCuts.Cut ℝ) (s : State A T full h) :=
  NativeSoftBodyAuxProgram.run slots leaders (visitor slots loc family) (leaf addr owner home degree slots loc family body order ordered widths pages empty assigned narrow mono rooted w src ordinal ranked)
    k p ⟨none,.root lo hi⟩ (NativeSoftBodyActiveFrames.origin full src) (NativeSoftBodyObservedPath.origin src _) (fresh k p lo) s

variable (view : NativeColdGeometry.View A none full)
variable (inverse : ∀x a,loc.handle x=some a → loc.address a=x)
variable (directory : Array Nat) (prepared : directory=NativeCappedFrameOwners.build view (NativeCutPatches.index full))

abbrev Counted (root : Nat) (start : Log A T full) (observe : X → Log A T full) (ref : X) :=
  {op : Action (context addr owner home degree) start observe ref //
    ∀budget,NativeSoftBodyCallbackInvariant.Keeps (fun c => NativeSoftBodyFrontierTransaction.futureMass owner root c≤budget) op}

include ordered widths empty assigned narrow mono rooted in
def countedLeaf :
    ∀{bit tag} {v : NativeColdGeometry.View A tag (.vertex bit)} (win : Window) {id parent}
      (c : NativeSoftBodyFusedTraversal.Cursor view v id parent (NativeClockBlueprint.size full))
      (_ : NativeSoftBodyFusedProgram.TerminalAt (.leaf bit) v id) (_ : id<NativeClockBlueprint.size full)
      (_ : NativeSoftBodyObservedPath.Packed c.pos win.2) (s : State A T full h),
      Counted addr owner home degree loc.ports.root (log s) issued
        (NativeCappedKernel.terminal (visitor slots loc family) (.leaf bit) win c.pos.native s) := by
  intro bit tag v win id parent pos ok room _within s
  let x := pos.pos.native.embed (.vertex bit)
  let cut := win.2.hi
  let state := NativeColdProgram.fee s 1
  change Counted addr owner home degree loc.ports.root (log s) issued (NativeColdObservation.visit slots loc (family x) x win.2 (pos.pos.native.lift _) state)
  unfold NativeColdObservation.visit
  cases atSite : loc.handle x with
  | none => exact ⟨NativeCappedAuxSweep.pure issued (state,none),fun _ _ _ _ h => h⟩
  | some a =>
    dsimp only
    split
    · exact ⟨NativeCappedAuxSweep.pure issued (state,none),fun _ _ _ _ h => h⟩
    · cases NativeColdObservation.selected win.2 (state.store.machine.key a) with
      | none => exact ⟨NativeCappedAuxSweep.pure issued (state,some ()),fun _ _ _ _ h => h⟩
      | some z =>
        let frames := (NativeSoftBodyFusedTraversal.terminal pos cut).frames
        let slotOf := fun u => (NativeSoftBodyEulerQueries.leaf src.index (ordinal u)).ownerSlot
        let observe := slotOf a
        let read := fun target => (NativeSoftBodyFrameRead.read src.index directory frames observe target).getD cut
        let cuts := fun (target : Site full) => read (NativeClockLCA.offset target)
        let cutAt := fun u => read (slotOf u)
        let path := NativeCappedPatchedPaths.leaf pos.pos cut
        have target (u) : slotOf u=NativeClockLCA.offset (loc.address u) := by simp only [slotOf,ranked,src.exact,NativeSoftBodyEulerQueries.leaf_offset]
        have observer : observe=NativeClockLCA.offset path.site := by
          rw [show observe=NativeClockLCA.offset (loc.address a) from target a,inverse x a atSite,NativeCappedPatchedPaths.leaf_site]
        have whole : cuts=pos.pos.native.lift (fun _ => cut) := by
          funext y
          have valid := NativeSoftBodyFrameRead.actual view (NativeCutPatches.index full) frames path (NativeSoftBodyFusedTraversal.observed pos ok room cut) y
          simp only [cuts,read,src.exact,prepared,observer,valid,Option.getD_some]
          exact congrFun (NativeCappedPatchedPaths.leaf_cuts pos.pos cut) y
        have priced : cutAt=NativePhysicalCalendar.cutsFor loc cuts := by
          funext u;exact congrArg read (target u)
        rw [←whole]
        refine ⟨NativeCappedAuxSweep.map (commit addr owner home degree slots loc family body order ordered widths pages empty assigned narrow mono rooted w x cuts cutAt priced a z state)
          issued (fun val => (val,none)) (fun _ => rfl),?_⟩
        intro bound
        apply NativeSoftBodyCallbackInvariant.mapped
        intro carry ready _ held
        exact (NativeSoftBodyFrontierTransaction.future_step addr owner home (w x) (order x) (pages x) (body x)
          cutAt a z state.store.machine.body carry ready.waiting).trans held

include ordered widths empty assigned narrow mono rooted in
def fusedLeaf : NativeSoftBodyFusedTraversal.Leaf (visitor slots loc family) view (NativeClockBlueprint.size full) (context addr owner home degree) := by
  intro bit tag v win id parent c fit space within s
  exact (countedLeaf addr owner home degree slots loc family body order ordered widths pages empty assigned narrow mono rooted w
    src ordinal ranked view inverse directory prepared win c fit space within s).val

include ordered widths empty assigned narrow mono rooted in
def fusedRoot (table : Array (Option (NativeColdBuild.Packet G pts))) (code : NativeColdBuild.Prepared G pts h full)
    (verified : NativeSoftBodyFusedProgram.Matches table (NativeClockBlueprint.size full) code.depth code.program view 0 0)
    (lo : ℝ) (hi : NativeCuts.Cut ℝ) (s : State A T full h) :=
  let words := NativeCappedFrameOwners.build view (NativeCutPatches.index full)
  let room := NativeClockBlueprint.size full
  let visit := visitor slots loc family
  let selected : NativeSoftBodyFusedTraversal.Leaf (h:=h) visit view room (context addr owner home degree) := fusedLeaf addr owner home degree slots loc family body order ordered widths pages empty assigned narrow mono rooted w src ordinal ranked view inverse words rfl
  let leaf : NativeSoftBodyWarmProgram.Select visit view room (context addr owner home degree) :=
    fun {bit tag leaf} win {id parent} c fit space heard s _header => @selected bit tag leaf win id parent c fit space heard s
  let execute := NativeSoftBodyWarmProgram.run slots code.leaders visit view room table leaf
    code.depth code.program ⟨none,.root lo hi⟩ (NativeSoftBodyFusedTraversal.origin view _) verified
    (fun _ seen => ⟨_,_,seen⟩) (fresh code.depth code.program lo) s
  let initial := NativeSoftBodyWarmProgram.blank room
  let operation : Action (context addr owner home degree) (log s) issued
      (NativeCappedKernel.run slots code.leaders visit code.depth code.program ⟨none,.root lo hi⟩
        (NativeSoftBodyFusedTraversal.origin view room).pos.native (fresh code.depth code.program lo) s) :=
    ⟨fun carry =>
       let got := execute.eval ⟨carry,initial⟩
       (got.1,NativeSoftBodyFrontierTransaction.retain got.2.base got.2.page),
     execute.prior,fun carry ready allowed => by
       let got := execute.eval ⟨carry,initial⟩
       obtain ⟨eq,next⟩ := execute.correct ⟨carry,initial⟩
         (show _ ∧ NativeSoftBodyWarmProgram.Good initial ∧ NativeSoftBodyWarmProgram.Logged initial from
            ⟨ready,⟨le_rfl,le_rfl⟩,⟨[],.init⟩⟩) allowed
       exact ⟨eq,NativeSoftBodyFrontierTransaction.retained addr owner home degree got.2.base next.1 got.2.page next.2.1 next.2.2⟩⟩
  operation

end UndirectedSSSP.NativeSoftBodyCarryLeaf

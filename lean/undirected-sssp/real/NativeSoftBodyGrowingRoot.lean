import NativeSoftBodyGrowingCallback

/-! Execute the selected sparse hook on the fused capped kernel itself.
The resident page is supplied at the current leaf after its ancestral clock
calls. Unregistered physical callbacks keep the same retained raw carry. -/

noncomputable section
set_option maxHeartbeats 2000000
namespace UndirectedSSSP.NativeSoftBodyGrowingRoot
open scoped NNReal
open NativeCappedAuxSweep (Context Action Log log issued)
open NativeSoftBodyGrowingCallback (Resident context)
open NativeSoftBodyGrowingRegistration (Entry read occurrence)
open NativeSoftBodyCarryLeaf (visitor)
open NativeSoftBodyFrontierTransaction (Carry Scope)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeColdProgram (Program Window fresh)
open NativeClockGaps (Anchors)
open NativePhysicalCalendar (Addressing)
open IndexedPassiveRetirement (TicketOrder)
open OriginalOutput (Graph)
open MarkTree (Site)
open PhysicalBusiness (GraphRows)
variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T→V}
variable {full : MarkTree.Tree ℝ} (v : NativeVirtualTree.View full) (p : NativeWarmPaths.Spine v.tree)
variable (addr : IndexedPassiveRetirement.Addressing T n) (owner : Fin n→Option (Fin b))
variable (home : Fin n→Nat) (degree : T→Nat)

def liftCarry {start : Log A T full} {see : X→Log A T full} {ref : X}
    (op : Action (NativeSoftBodyCarryLeaf.context addr owner home degree) start see ref) :
    Action (context addr owner home degree m) start see ref where
  eval r :=
    let bank := r.state.bank
    let answer := op.eval bank.shared.carry
    let after : NativeSoftBodyGrowingAt.Bank n m b := {bank with shared:={bank.shared with carry:=answer.2}}
    (answer.1,{r with state:={r.state with bank:=after}})
  prior := op.prior
  correct r good allowed :=
    let answer := op.correct r.state.bank.shared.carry good.carry allowed
    ⟨answer.1,good.locals,good.held,answer.2⟩

def charge {start : Log A T full} {see : X→Log A T full} {ref : X}
    (op : Action (context addr owner home degree m) start see ref) :
    Action (context addr owner home degree m) start see ref where
  eval r :=
    let bank := r.state.bank
    op.eval {r with state:={r.state with bank:={bank with work:=bank.work+3}}}
  prior := op.prior
  correct r good allowed := op.correct _ ⟨good.locals,good.held,good.carry⟩ allowed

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


variable (src : NativeSoftBodyActiveFrames.Source full) (ordinal : A→Nat) (ranked : ∀a,ordinal a=OrderedCuts.rank (loc.address a))
variable (view : NativeColdGeometry.View A none full)
variable (inverse : ∀x a,loc.handle x=some a → loc.address a=x)
variable (directory : Array Nat) (prepared : directory=NativeCappedFrameOwners.build view (NativeCutPatches.index full))
variable (compare : DecidableLE ℝ) (groups : NativeSoftBodyFusedRoster.Directory n p.width)
variable (focus : Fin b) (lookup : (a : A)→Option {e : Entry v p loc // e.handle=a})
variable (wires : Vector (Option (Entry v p loc)) (2^h))

include ordered widths empty assigned narrow mono rooted in
def selectWith :
    NativeSoftBodyWarmProgram.Select (visitor slots loc family) view (NativeClockBlueprint.size full)
      (context addr owner home degree p.width) := by
  intro bit tag leaf win id parent pos fit space within s headers
  let x := pos.pos.native.embed (.vertex bit)
  let cut := win.2.hi
  let state := NativeColdProgram.fee s 1
  change Action _ (log s) issued (NativeColdObservation.visit slots loc (family x) x win.2 (pos.pos.native.lift _) state)
  unfold NativeColdObservation.visit
  cases atSite : loc.handle x with
  | none => exact NativeCappedAuxSweep.pure issued (state,none)
  | some a =>
    dsimp only
    split
    · exact NativeCappedAuxSweep.pure issued (state,none)
    · cases chosen : NativeColdObservation.selected win.2 (state.store.machine.key a) with
      | none => exact NativeCappedAuxSweep.pure issued (state,some ())
      | some z =>
        let frames := (NativeSoftBodyFusedTraversal.terminal pos cut).frames
        let slotOf := fun u => (NativeSoftBodyEulerQueries.leaf src.index (ordinal u)).ownerSlot
        let observe := slotOf a
        let query := fun target => (NativeSoftBodyFrameRead.read src.index directory frames observe target).getD cut
        let cuts := fun (target : Site full) => query (NativeClockLCA.offset target)
        let cutAt := fun u => query (slotOf u)
        let path := NativeCappedPatchedPaths.leaf pos.pos cut
        have target (u) : slotOf u=NativeClockLCA.offset (loc.address u) := by
          simp only [slotOf,ranked,src.exact,NativeSoftBodyEulerQueries.leaf_offset]
        have observer : observe=NativeClockLCA.offset path.site := by
          rw [show observe=NativeClockLCA.offset (loc.address a) from target a,inverse x a atSite,NativeCappedPatchedPaths.leaf_site]
        have whole : cuts=pos.pos.native.lift (fun _ => cut) := by
          funext y
          have valid := NativeSoftBodyFrameRead.actual view (NativeCutPatches.index full) frames path (NativeSoftBodyFusedTraversal.observed pos fit space cut) y
          simp only [cuts,query,src.exact,prepared,observer,valid,Option.getD_some]
          exact congrFun (NativeCappedPatchedPaths.leaf_cuts pos.pos cut) y
        have priced : cutAt=NativePhysicalCalendar.cutsFor loc cuts := by
          funext u;exact congrArg query (target u)
        rw [←whole]
        let ordinary := NativeSoftBodyCarryLeaf.commit addr owner home degree slots loc family body order ordered widths
          pages empty assigned narrow mono rooted w x cuts cutAt priced a z state
        let fallback := liftCarry (m:=p.width) addr owner home degree ordinary
        let wrap (op : Action (context addr owner home degree p.width) (log state) log
            (NativeColdPhysical.callback slots loc (family x) x a cuts
            (ClosedPhysicalRoot.event loc.ports a z state.store.machine.body.next) state)) :=
          NativeCappedAuxSweep.map (charge addr owner home degree op) issued
            (fun val => (val,(none : Option Unit))) (fun _ => rfl)
        cases housed : body x with
        | none => exact wrap fallback
        | some which =>
          by_cases belongs : which=focus
          ·
            cases resident : lookup a with
            | none => exact wrap fallback
            | some entry =>
              let c : NativeSoftBodyFusedOccurrence.Cursor view :=
                ⟨bit,tag,leaf,id,parent,pos,fit,space,win.1,win.2,within,state.store.machine.key a,
                  ClosedPhysicalRoot.event loc.ports a z state.store.machine.body.next,chosen⟩
              let here := occurrence v p loc a entry c (inverse x a atSite)
              have scope : Scope addr owner (order x) (some which) := by
                simpa only [housed] using assigned x
              exact wrap (NativeSoftBodyGrowingCallback.commit addr owner home degree slots loc compare src.index
                directory headers groups (w x) here x a z cuts cutAt priced state which (order x) (pages x)
                (empty x) scope (widths x) (ordered x) (narrow x) mono rooted)
          · exact wrap fallback

include ordered widths empty assigned narrow mono rooted in
def select :
    NativeSoftBodyWarmProgram.Select (visitor slots loc family) view (NativeClockBlueprint.size full)
      (context addr owner home degree p.width) :=
  selectWith v p addr owner home degree slots loc family body order ordered widths pages empty assigned narrow mono rooted
    w src ordinal ranked view inverse directory prepared compare groups focus (read v p loc slots wires)

include ordered widths empty assigned narrow mono rooted in
def root (table : Array (Option (NativeColdBuild.Packet G pts))) (code : NativeColdBuild.Prepared G pts h full)
    (verified : NativeSoftBodyFusedProgram.Matches table (NativeClockBlueprint.size full) code.depth code.program view 0 0)
    (lo : ℝ) (hi : NativeCuts.Cut ℝ) (s : State A T full h) :=
  let words := NativeCappedFrameOwners.build view (NativeCutPatches.index full)
  let leaf : NativeSoftBodyWarmProgram.Select (visitor slots loc family) view (NativeClockBlueprint.size full)
      (context addr owner home degree p.width) := by
    intro bit tag node win id parent pos fit space within s page
    exact select v p addr owner home degree slots loc family body order ordered widths pages empty assigned narrow mono rooted
      w src ordinal ranked view inverse words rfl compare groups focus wires win pos fit space within s page
  NativeSoftBodyWarmProgram.run slots code.leaders (visitor slots loc family) view (NativeClockBlueprint.size full) table (@leaf)
    code.depth code.program ⟨none,.root lo hi⟩ (NativeSoftBodyFusedTraversal.origin view _) verified
    (fun _ seen => ⟨_,_,seen⟩) (fresh code.depth code.program lo) s

end UndirectedSSSP.NativeSoftBodyGrowingRoot

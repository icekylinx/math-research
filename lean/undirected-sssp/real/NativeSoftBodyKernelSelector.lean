import NativeSoftBodyGrowingRoot

/-! The selected numerical callback constructs its physical cursor and
frame lookup exactly once. A caller supplies its own persistent action
for that cursor, including the actual current root header page. -/

noncomputable section
set_option maxHeartbeats 2600000
namespace UndirectedSSSP.NativeSoftBodyKernelSelector
open scoped NNReal
open NativeCappedAuxSweep (Context Action Log log issued)
open NativeSoftBodyCarryLeaf (visitor)
open NativeColdPhysical (State)
open NativeColdOffers (Handles)
open NativeCuts (Cut)
open OriginalOutput (Graph)
open MarkTree (Site)
open PhysicalBusiness (GraphRows)
variable {A T V I U : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {point : T→V}
variable {full : MarkTree.Tree ℝ} (slots : Handles A h) (loc : NativePhysicalCalendar.Addressing A T full)
variable (family : Site full→GraphRows G point) (ctx : Context (Log A T full) U)
variable (view : NativeColdGeometry.View A none full)

abbrev Driver := (c : NativeSoftBodyFusedOccurrence.Cursor view) → (x : Site full) → (a : A) → (z : ℝ) →
  (cuts : Site full→Cut ℝ) → (cutAt : A→Cut ℝ) → cutAt=NativePhysicalCalendar.cutsFor loc cuts →
  (s : State A T full h) → loc.address a=c.slot.pos.native.embed (.vertex c.bit) → loc.handle x=some a →
  NativeSoftBodyWarmProgram.Page (NativeClockBlueprint.size full) →
  Action ctx (log s) log (NativeColdPhysical.callback slots loc (family x) x a cuts
    (ClosedPhysicalRoot.event loc.ports a z s.store.machine.body.next) s)

variable (src : NativeSoftBodyActiveFrames.Source full) (ordinal : A→Nat) (ranked : ∀a,ordinal a=OrderedCuts.rank (loc.address a))
variable (inverse : ∀x a,loc.handle x=some a → loc.address a=x)
variable (directory : Array Nat) (prepared : directory=NativeCappedFrameOwners.build view (NativeCutPatches.index full))

def select (drive : Driver slots loc family ctx view) :
    NativeSoftBodyWarmProgram.Select (visitor slots loc family) view (NativeClockBlueprint.size full) ctx := by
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
        let c : NativeSoftBodyFusedOccurrence.Cursor view :=
          ⟨bit,tag,leaf,id,parent,pos,fit,space,win.1,win.2,within,state.store.machine.key a,
            ClosedPhysicalRoot.event loc.ports a z state.store.machine.body.next,chosen⟩
        let action := drive c x a z cuts cutAt priced state (inverse x a atSite) atSite headers
        exact NativeCappedAuxSweep.map action issued (fun val => (val,(none : Option Unit))) (fun _ => rfl)

end UndirectedSSSP.NativeSoftBodyKernelSelector

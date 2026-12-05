import NativeSoftBodyWarmPageAtlas
import NativeSoftBodyGridTraversal
import NativeSoftBodyHeaderPresence

/-! The selected visits and the transported native header page use the same
physical packet directory. Any leaf client may use this agreement at the
instant that it inspects a saved header, between sibling callbacks. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyWarmRootGrid
open scoped NNReal
open NativeCappedAuxSweep (Context Log)
open NativeSoftBodyFusedTraversal (origin)
open NativeSoftBodyWarmProgram (Select Resident)
open NativeSoftBodyCallbackInvariant (Keeps)
open NativeSoftBodyHeaderFields (Agrees)
open NativeSoftBodyPacketAtlas (Row Report)
open NativeSoftBodyPacketDescent (initial)
open NativeSoftBodyWarmPageAtlas (SafeLeaves Invariant)
open NativeSoftBodyFusedProgram (Matches)
open NativeColdPhysical (State)
open NativeColdGeometry (View)
open NativeColdBuild (Packet)
open NativeColdProgram (Program fresh)
open NativeClockGaps (Anchors)
open NativeColdOffers (Handles)
open NativeSplitBlocks (Index)
open NativeSoftBodyObservedGrid (Seen)
open OriginalOutput (Graph)
open MarkTree (Site)
variable {A T V I : Type} [DecidableEq A] [DecidableEq T] {G : Graph V ℝ≥0 I} {pts : Anchors A V} {point : T → V}
variable {h k : Nat} {full : MarkTree.Tree ℝ}
variable (slots : Handles A h) (leaders : Array (Index h)) (loc : NativePhysicalCalendar.Addressing A T full)
variable (family : Site full → PhysicalBusiness.GraphRows G point) (view : View A none full)
variable (table : Array (Option (Packet G pts))) (p : Program G pts h k full)
local notation "vis" => NativeObservedWaitingExecution.visitor slots loc family
variable (lo : ℝ) (hi : NativeCuts.Cut ℝ) (s : State A T full h)
variable (ok : Matches table room k p view 0 0) (normal : NativeSoftBodySpacedTree.Normal k p none)

def execute {U : Type} {ctx : Context (Log A T full) U} (leaf : Select vis view room ctx) :=
  NativeSoftBodyWarmProgram.run slots leaders vis view room table leaf k p ⟨none,.root lo hi⟩
    (origin view room) ok (fun _ seen => ⟨_,_,seen⟩) (fresh k p lo) s

include normal in
theorem common (empty_ : s.samples=[]) :
    ∃lookup : Nat → Option Row,
      (∀x∈(NativeCappedKernel.begin slots leaders vis p lo hi s).1.samples,Seen lookup none 0 view lo hi x.reading) ∧
      (∀(U : Type) (ctx : Context (Log A T full) U) (leaf : Select vis view room ctx) (P : U → Prop),
        SafeLeaves vis view room lookup P leaf →
        Keeps (Invariant room lookup P) (execute slots leaders loc family view table p lo hi s ok leaf)) ∧
      ∀(U : Type) (ctx : Context (Log A T full) U) (leaf : Select vis view room ctx) j r,lookup j=some r →
        ∃i : Fin room,i.val=j ∧ NativeSoftBodyCallbackTrigger.Hit (NativeSoftBodyHeaderPresence.Present i)
          (execute slots leaders loc family view table p lo hi s ok leaf) := by
  let a := NativeSoftBodyPacketDescent.root slots leaders vis k p lo hi s
  let rows := Report slots leaders vis table k p 0 [a]
  let lookup := NativeSoftBodyPacketAtlas.bank rows
  have tr := initial slots leaders vis k p lo hi s
  have checked := NativeSoftBodyPacketAtlas.checked slots leaders vis table k p ok [a] tr
  have record_ := fun j r (hit : rows j r) => NativeSoftBodyPacketAtlas.read checked hit
  refine ⟨lookup,?_,?_,?_⟩
  · apply NativeSoftBodyGridTraversal.readSamples slots leaders loc family lookup k p view lo hi s empty_
    intro n x mem
    exact NativeSoftBodyGridTraversal.run slots leaders loc family table lookup k p ok normal none [a] tr
      (by intro b seen;obtain rfl := List.mem_singleton.mp seen;exact ⟨rfl,rfl⟩)
      record_ a List.mem_cons_self n x mem
  · intro U ctx leaf P safe
    apply NativeSoftBodyWarmPageAtlas.guarded slots leaders vis view room table leaf lookup P safe
    exact ⟨[a],true,a.output,tr,List.mem_cons_self,record_⟩

  · intro U ctx leaf j r seen
    have found : rows j r := NativeSoftBodyPacketAtlas.fromBank seen
    obtain ⟨x,mem,wrote⟩ := NativeSoftBodyFirstSave.occurs slots leaders vis table k p 0 [a] tr j r found
    obtain rfl := List.mem_singleton.mp mem
    have space := NativeSoftBodyHeaderPresence.inRoom slots leaders vis table k p _ ok _ _ _ j wrote
    refine ⟨⟨j,space⟩,rfl,?_⟩
    apply NativeSoftBodyHeaderPresence.opened
    exact wrote

end UndirectedSSSP.NativeSoftBodyWarmRootGrid

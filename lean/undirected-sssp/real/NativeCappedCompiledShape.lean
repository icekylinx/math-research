import NativeCappedCompiledNode
import NativeCappedExhaustion

/-! The actual registered packet and geometry compiler supplies a
recursive shape for its returned program, from the original tape alone.
The physical run therefore exhausts every named leaf in its root. -/

noncomputable section
set_option maxHeartbeats 2500000
namespace UndirectedSSSP.NativeCappedCompiledShape

open scoped NNReal
open NativeColdGeometry (Tree View)
open NativeClockGaps (Anchors Leg)
open NativeColdRegistration (Valid)
open NativePacketReady (Ready)
open NativeClockBlueprint (size)
open NativeColdFrontier (Head)
open NativeColdBuild (Packet Prepared)
open NativeColdOffers (Handles)
open NativeCappedOwnedRanks (Numbered)
open NativeCappedShape (Shape Own)
open OrderedCuts (rank)
open OriginalOutput (Graph)
open MarkTree (Site)
variable {A V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable {h : Nat} (slots : Handles A h) (fallback : A) (spare : Nat → ℝ≥0) (roads : ∀a b,Leg G pts a b)
variable (reserve : Nat → ℝ) (positive : ∀i,0≤reserve i)
local notation "lookup" => NativeColdGeometry.read slots.names

include positive in
theorem fromView (n k : Nat) {t : Tree} (v : View A none t) (table : Array (Option (Packet G pts)))
    (valid : Valid lookup reserve 0 0 v) (ready : Ready lookup fallback spare roads table v)
    (depth : size t≤k) (ids : size t≤n) (tape : rank.lpack t≤2^h) (name : Site t → Option A) (num : Numbered lookup 0 name) :
    let bank := NativeColdOffsets.build h n (NativeColdAuxiliary.root v)
    ∃code,NativeColdBuild.fromView table bank k v=some code ∧ Nonempty (Shape slots bank.leaders k code name) := by
  intro bank
  have uniq := NativeCappedAuxNames.unique v valid
  cases v with
  | quiet t =>
    have silent : ∀a,¬Own name a := by
      rintro a ⟨x,hx⟩
      have none := valid (rank x) (Nat.zero_le _) (by simpa using OrderedCuts.rank_lt x)
      simp [num x,Nat.zero_add,none] at hx
    cases k <;> exact ⟨_,rfl,⟨⟨silent⟩⟩⟩
  | real b j idx a =>
    let hd := Head.real b j idx a
    have actual := NativeCappedPhysicalOrigins.band hd (p:=none) valid
    have last : hd.segment.last<2^h := actual.2.2.1.trans_le (by simpa using tape)
    apply NativeCappedCompiledNode.node slots fallback spare roads table reserve positive _ uniq n k hd (NativeColdBuild.full h)
      (p:=none) valid ready (.here _) depth (by simpa using ids) _ name num
    exact ⟨Nat.zero_le _,by change hd.segment.last≤2^h-1;omega⟩
  | clock w pos rad j span left right =>
    let hd := Head.clock w pos rad j span left right
    have fit := valid.2.2.2.1
    have last : span.last<2^h := fit.2.2.1.trans_le (by simpa using tape)
    apply NativeCappedCompiledNode.node slots fallback spare roads table reserve positive _ uniq n k hd (NativeColdBuild.full h)
      (p:=none) valid ready (.here _) depth (by simpa using ids) _ name num
    exact ⟨Nat.zero_le _,by change span.last≤2^h-1;omega⟩

include positive in
theorem build (t : Tree) (widths : CompleteNativeGrid.PositiveWidths t) (tape : rank.lpack t≤2^h)
    (name : Site t → Option A) (num : Numbered lookup 0 name) :
    let table := NativeCappedPrepared.packets fallback spare roads reserve slots.names t widths
    ∃code,NativeColdBuild.build table reserve slots.names t widths=some code ∧
      Nonempty (Shape slots code.leaders code.depth code.program name) := by
  intro table
  let geom := NativeColdGeometry.build reserve lookup none 0 0 t widths
  let bank := NativeColdOffsets.build h geom.nextNode (NativeColdAuxiliary.root geom.view)
  have valid := NativeColdRegistration.registered reserve lookup none 0 0 t widths
  have size_ : size t=geom.nextNode := by simpa [geom] using (NativeColdGeometry.measured reserve lookup none 0 0 t widths).1.symm
  have ready := NativePacketReady.materialized lookup fallback spare roads geom.view valid (n:=geom.nextNode) (by omega)
  obtain ⟨p,done_,shape⟩ := fromView slots fallback spare roads reserve positive geom.nextNode geom.nextNode geom.view table
    valid ready size_.le size_.le tape name num
  refine ⟨⟨geom.nextNode,bank.leaders,p⟩,?_,shape⟩
  change (do let p ← NativeColdBuild.fromView table bank geom.nextNode geom.view
             pure (⟨geom.nextNode,bank.leaders,p⟩ : Prepared G pts h t))=_
  rw [show NativeColdBuild.fromView table bank geom.nextNode geom.view=some p from done_];rfl

end UndirectedSSSP.NativeCappedCompiledShape

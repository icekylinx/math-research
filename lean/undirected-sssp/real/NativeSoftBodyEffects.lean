import NativeReadyChronology
import NativeEntryRelease
import NativeActivePropagation
import NativeSoftBodyRecords
import NativeCappedMemoryEffects
import NativeCappedPurchasedItems

/-! Selecting an observer's soft roster preserves all registered physical
writes, including writes arriving from another body. Ready purchases
use the original globally numbered batch. -/
noncomputable section
namespace UndirectedSSSP.NativeSoftBodyEffects
open scoped NNReal
open NativePhysicalCalendar (Addressing Sample State)
open PhysicalBusiness (GraphRows)
open OriginalOutput (Graph)
open ClosedPhysicalRoot (Book)
open MarkTree (Site)
open NativeClockGaps (Anchors)
open NativeCappedObservedTransactions (visit holds)
variable {A T V I : Type} {G : Graph V ℝ≥0 I} {point : T→V} [DecidableEq T] [DecidableEq A]
variable {full : MarkTree.Tree ℝ} {r s : GraphRows G point}
omit [DecidableEq A] [DecidableEq T] in
theorem written (same : r.batches=s.batches) {rec y order z} (w : DirectReceipts.Written r rec y order z) :
    DirectReceipts.Written s rec y order z := ⟨same ▸ w.copied⟩

omit [DecidableEq A] [DecidableEq T] in
theorem received (same : r.batches=s.batches) {b : Book A T} (h : DirectReceipts.History r b) :
    DirectReceipts.History s b :=
  ⟨h.earlier,fun x hx i o z w => h.delivered x hx i o z (written same.symm w),
   fun x hx y hy lt i o z w => h.thenRead x hx y hy lt i o z (written same.symm w)⟩

omit [DecidableEq A] [DecidableEq T] in
theorem early (same : r.batches=s.batches) {st : State A T full} (h : NativeEntryRelease.EarlyReads r st) :
    NativeEntryRelease.EarlyReads s st :=
  ⟨received same h.1,h.2.1,fun x hx y hy lt i z w => h.2.2 x hx y hy lt i z (written same.symm w)⟩

omit [DecidableEq A] [DecidableEq T] in
theorem installed (same : r.batches=s.batches) {st : State A T full} {loc : Addressing A T full}
    (h : NativeActivePropagation.LiteralOffers r loc st) : NativeActivePropagation.LiteralOffers s loc st :=
  fun x hx batch present => h x hx batch (same.symm ▸ present)

omit [DecidableEq A] [DecidableEq T] in
def item (same : r.batches=s.batches) (i : ReadyItems.Registration r) : ReadyItems.Registration s :=
  { i with installed:=same.symm.trans i.installed }

def data (book : Book A T) (samples : List (Sample A T full)) : State A T full :=
  ⟨⟨book,fun _ => 0,fun _ => 0,fun _ => false⟩,samples⟩

variable (loc : Addressing A T full) (base : GraphRows G point) (family : Site full→GraphRows G point)
variable (batches : ∀x,(family x).batches=base.batches)
variable (slots : NativeColdOffers.Handles A h) (leaders : Array (NativeSplitBlocks.Index h))
variable {pts : Anchors A V} (j : NativeRootForest.Job A T)

include batches in
theorem run (code : NativeColdProgram.Program G pts h k full) (lo : ℝ) (hi : NativeCuts.Cut ℝ)
    (st : NativeColdPhysical.State A T full h)
    (prior : NativeCappedMemoryEffects.History loc base (NativeColdPhysical.physical st)) :
    let result := (NativeCappedKernel.begin slots leaders (visit slots loc family) code lo hi st).1
    NativeCappedMemoryEffects.History loc base (NativeColdPhysical.physical result) := by
  let P := fun b xs (_ : A→Bool) => NativeActivePropagation.LiteralOffers base loc (data b xs) ∧ NativeEntryRelease.EarlyReads base (data b xs)
  have init : holds P st := ⟨prior.issued,prior.reads⟩
  have all := NativeCappedObservedTransactions.run slots leaders loc family P (by
    intro x a _ cuts z before _ old
    let f := ClosedPhysicalRoot.event loc.ports a z before.book.next
    exact ⟨installed (batches x) (NativeActivePropagation.commit (family x) loc x a cuts f before
      (installed (batches x).symm old.1)),
      early (batches x) (NativeEntryRelease.act_earlier loc (family x) x a cuts f before (early (batches x).symm old.2))⟩)
    _ code ⟨none,.root lo hi⟩ ⟨id,id⟩ (NativeColdProgram.fresh k code lo) st init
  exact ⟨all.1,all.2⟩

include batches in
theorem purchases (i : ReadyItems.Registration base) (code : NativeColdProgram.Program G pts h k full) (lo : ℝ)
    (hi : NativeCuts.Cut ℝ) (st : NativeColdPhysical.State A T full h)
    (prior : NativeReadyChronology.History i loc (NativeColdPhysical.physical st)) :
    let result := (NativeCappedKernel.begin slots leaders (visit slots loc family) code lo hi st).1
    NativeReadyChronology.History i loc (NativeColdPhysical.physical result) := by
  let P := fun b xs (_ : A→Bool) => NativeReadyChronology.History i loc (data b xs)
  have init : holds P st := ⟨prior.permanent,prior.consumed,prior.observed⟩
  have result := NativeCappedObservedTransactions.run slots leaders loc family P (by
    intro x a _ cuts z before _ old
    let atSite := item (batches x).symm i
    let f := ClosedPhysicalRoot.event loc.ports a z before.book.next
    have history := NativeReadyChronology.commit atSite loc x a cuts f before ⟨old.permanent,old.consumed,old.observed⟩
    exact ⟨history.permanent,history.consumed,history.observed⟩)
    _ code ⟨none,.root lo hi⟩ ⟨id,id⟩ (NativeColdProgram.fresh k code lo) st init
  exact ⟨result.permanent,result.consumed,result.observed⟩

end UndirectedSSSP.NativeSoftBodyEffects

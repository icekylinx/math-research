import NativePhysicalScaleIncome
import NativeQuotedMetricProgram
import NativeQuotedProbeBound

/-! Bound the installed recursive credit of a mixed-price cold program by
the scale allowance of the very same physical job and leaf-name tape. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
namespace UndirectedSSSP.NativeMixedRootIncome
open scoped NNReal
open NativeCappedForest (ClockTree)
open NativeCertificateRouter (Quote)
open NativeClockGaps (Anchors)
open OriginalOutput (Graph)
open NativeReserveMetricBounds (names)
open NativeColdBuild (Prepared)
open NativeRetimePayment (backward)
open NativeCappedRecursiveCredit (budget)
open OrderedCuts (rank)
open MarkTree (Site)
variable {A V J : Type} {G : Graph V ℝ≥0 J} {pts : Anchors A V}
  (quoted : ∀a b,Quote G pts a b) (dist : A→A→ℝ≥0) (triangle : ∀a b c,dist a c≤dist a b+dist b c)
  (t : ClockTree) (positive : CompleteNativeGrid.PositiveWidths t) (ordered : OrderedCuts.Hierarchy t) (name : Site t→Option A)
  (fallback : A)
local notation "price" => fun a b => (quoted a b).amount
local notation "roads" => fun a b => (quoted a b).leg
local notation "rad" => NativePhysicalReserveTable.reserve roads t name
local notation "extra" => NativePhysicalReserveTable.spare roads t name
local notation "src" => NativeAdjacentRetime.metric price t positive name
local notation "tree" => NativeRetimePayment.tree 2 (by decide) src
local notation "w" => NativeAdjacentPhysicalPlan.widths price t positive ordered name
local notation "slots" => NativeColdLeaves.names t name
local notation "packets" => NativeCappedPrepared.packets fallback extra roads rad slots tree w
local notation "payment" => NativeAdjacentPhysicalPlan.payment price t positive ordered name

include triangle in
theorem program (agree : NativeAdjacentPhysicalPlan.Agrees price dist t name)
    (code : Prepared G pts (NativeColdLeaves.width t) tree) (found : NativeColdBuild.build packets rad slots tree w=some code) :
    budget code.depth code.program≤4*rank.lpack t+6*NativeScaleClocks.allowance none (NativeScaleMass.native 2 (by decide) src) := by
  let read := NativeColdGeometry.read slots
  let actual := name ∘ backward payment
  let geom := NativeColdGeometry.build rad read none 0 0 tree w
  let bank := NativeColdOffsets.build (NativeColdLeaves.width t) geom.nextNode (NativeColdAuxiliary.root geom.view)
  have original (x : Site t) : read (0+rank x)=name x := by
    simpa only [Nat.zero_add] using NativeColdGeometry.physical t name x
  have numbered (x : Site tree) : read (rank x)=actual x := by
    have e := NativeRetimePayment.ordinal payment (backward payment x)
    rw [NativeRetimePayment.onto] at e
    rw [e]
    simpa only [actual,Function.comp_apply,Nat.zero_add] using original (backward payment x)
  have namesEq : names tree actual=names t name := by
    calc
      _=names tree (fun x => read (0+rank x)) := congrArg (names tree) (funext fun x => by simp only [Nat.zero_add];exact (numbered x).symm)
      _=names t (fun x => read (0+rank x)) := NativePhysicalScaleIncome.read_names payment read 0
      _=_ := congrArg (names t) (funext original)
  change (do let v ← NativeColdBuild.fromView packets bank geom.nextNode geom.view
             pure (⟨geom.nextNode,bank.leaders,v⟩ : Prepared _ _ _ tree))=some code at found
  cases comp : NativeColdBuild.fromView packets bank geom.nextNode geom.view with
  | none => simp [comp] at found
  | some v =>
    rw [comp] at found
    rw [←Option.some.inj found]
    have valid := NativeColdRegistration.registered rad read none 0 0 tree w
    have extent := (NativeColdGeometry.measured rad read none 0 0 tree w).1
    have ready := NativePacketReady.materialized read fallback extra roads geom.view valid
      (n:=geom.nextNode) (by simpa using extent.ge)
    have reserveEq := (NativeRetimeReserve.reserve_eq roads payment name).symm
    have spareEq := (NativeRetimeReserve.spare_eq roads payment name).symm
    have priced : ∀a∈names tree actual,∀b∈names tree actual,NativePhysicalReserveTree.bill ((roads) a b)=dist a b := by
      rw [namesEq]
      intro a ha b hb
      apply NNReal.coe_injective
      exact ((quoted a b).priced).trans (congrArg (fun z : ℝ≥0 => (z:ℝ)) (agree a ha b hb))
    have funded : NativePhysicalViewBudget.Funded dist read fallback extra roads geom.view := by
      rw [spareEq]
      exact NativePhysicalIncomeFunding.funded dist triangle actual roads read numbered priced fallback
        (NativeCappedMetricPlaces.root actual) geom.view (reserveEq ▸ valid)
    have cost := NativePhysicalProgramIncome.fromView read fallback extra roads packets bank geom.nextNode geom.view ready comp
    have funds := NativePhysicalViewBudget.charge_le dist read fallback extra roads geom.view funded
    have local_ := NativePhysicalScaleIncome.view dist read rad geom.view 0 0 w valid
    have belongs := NativePhysicalScaleIncome.source price dist read 0 t positive name original agree
    have assigned := NativePhysicalScaleIncome.assigned dist read none 0 src
      (NativeScaleMass.safe 2 (by decide) src (NativeAdjacentPhysicalPlan.ordered price t positive ordered name)) belongs
    have treeShape : NativePhysicalRetime.original src=t := NativeAdjacentRetime.shape price t positive name
    rw [treeShape] at assigned
    exact cost.le.trans (funds.trans (local_.trans assigned))

end UndirectedSSSP.NativeMixedRootIncome

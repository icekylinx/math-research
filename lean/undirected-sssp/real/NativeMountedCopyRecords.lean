import NativeMountedCopyCalendar
import NativeCappedCompiledShape
import NativeCappedMemoryLayout
import NativeCappedProgramRanges

/-! The actual normalized copy calendar and all-depth accounting use one
compiled program. The per-rank handle directory supplies its real sorted
coverage, temporal layout, and child ranges. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedCopyRecords
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank)
open NativeGraftedClocks (Root Forest)
open NativeMemoryGraft (Fees)
open NativeMountedCopyCalendar (Name)
open MarkTree (Site)
open OrderedCuts (rank)
set_option quotPrecheck false
set_option maxHeartbeats 1500000
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}
variable (fees : Fees q ε) (f : Forest bank) (eps : 0<ε) (r : Root bank)
  (actual : r.raw∈NativeBufferedForest.run q limit)
local notation "T" => NativeMountedExteriorInstall.install f eps r
local notation "prior" => NativeMountedCopyFibers.tree fees T
local notation "tag" => NativeMountedCopyCalendar.tag fees f eps r actual
local notation "h" => NativeColdLeaves.width prior
local notation "fit" => NativeMountedCopyCalendar.payment fees f eps r actual
local notation "clock" => NativeMountedCopyCalendar.tree fees f eps r actual
local notation "code" => NativeMountedCopyCalendar.compile fees f eps r actual
local notation "source" => NativeMountedCopyCalendar.fallback fees f eps r
local notation "legs" => (fun a b : Name fees T => (NativeMountedCopyCalendar.road a b).leg)
local notation "dist" => (fun a b : Name fees T => NativeMountedCopyCalendar.metric a b)
local notation "radius" => NativePhysicalReserveTable.spare legs prior tag
local notation "rad" => NativePhysicalReserveTable.reserve legs prior tag
local notation "positive" => NativeMountedCopyCalendar.positive fees f eps r actual

theorem ordinal (x : Site prior) (a : Name fees T) (stored : tag x=some a) : a.rank.val=rank x := by
  unfold NativeMountedCopyCalendar.tag at stored
  split at stored
  next => contradiction
  next =>
    obtain rfl := Option.some.inj stored
    rfl

def slots : NativeColdOffers.Handles (Name fees T) h where
  names := NativeColdLeaves.names prior tag
  position := fun a => ⟨a.rank.val,a.rank.isLt.trans Nat.lt_log2_self⟩
  inverse i a present := by
    by_cases real : i.val<rank.lpack prior
    · let x := NativeColdLeaves.decode prior ⟨i.val,real⟩
      have eq : NativeColdLeaves.address prior x=i := Fin.ext (NativeColdLeaves.numbered prior _)
      have lit := NativeColdLeaves.named prior tag x
      rw [eq,present] at lit
      exact Fin.ext ((ordinal fees f eps r actual x a lit.symm).trans (NativeColdLeaves.numbered prior _))
    · rw [NativeColdLeaves.virtual prior tag i (le_of_not_gt real)] at present
      contradiction

local notation "bankSlots" => slots fees f eps r actual
def address (a : Name fees T) : Site clock := NativeRetimePayment.forward fit (NativeColdLeaves.decode prior a.rank)
def handle (x : Site clock) := tag (NativeRetimePayment.backward fit x)
local notation "handleAt" => handle fees f eps r actual

theorem inverse (x : Site clock) (a : Name fees T) (got : handleAt x=some a) :
    address fees f eps r actual a=x := by
  let y := NativeRetimePayment.backward fit x
  have eq : NativeColdLeaves.decode prior a.rank=y := NativeGraftRanks.injective _
    ((NativeColdLeaves.numbered prior _).trans (ordinal fees f eps r actual y a got))
  exact (congrArg (NativeRetimePayment.forward fit) eq).trans (NativeRetimePayment.onto fit x)

theorem numbered : NativeCappedOwnedRanks.Numbered (NativeColdGeometry.read (bankSlots).names) 0 handleAt := by
  intro x
  let y := NativeRetimePayment.backward fit x
  have order := (NativeRetimePayment.ordinal fit y).symm
  rw [show NativeRetimePayment.forward fit y=x from NativeRetimePayment.onto fit x] at order
  change tag y=NativeColdGeometry.read (NativeColdLeaves.names prior tag) (0+rank x)
  rw [Nat.zero_add,←order]
  exact (NativeColdGeometry.physical _ _ y).symm

local notation "tape" => NativeCappedPrepared.packets source radius legs rad (bankSlots).names clock positive

theorem built : NativeColdBuild.build tape rad (bankSlots).names clock positive=some code := by
  unfold NativeMountedCopyCalendar.compile
  simp only [NativeNumericReserves.table_exact dist legs NativeMountedCopyCalendar.priced prior tag]
  exact (Option.some_get _).symm

theorem shape : Nonempty (NativeCappedShape.Shape bankSlots (code).leaders (code).depth (code).program handleAt) := by
  obtain ⟨saved,found,structured⟩ := NativeCappedCompiledShape.build bankSlots source radius legs rad
    (NativePhysicalReserveTable.nonnegative legs prior tag) clock positive
    ((NativeRetimePayment.size fit).le.trans (Nat.le_of_lt Nat.lt_log2_self)) handleAt (numbered fees f eps r actual)
  exact Option.some.inj (found.symm.trans (built fees f eps r actual)) ▸ structured

theorem ranges : NativeCappedProgramRanges.Matches (code).depth (code).program (NativeColdBuild.full h) :=
  NativeCappedProgramRanges.build tape rad (bankSlots).names clock positive (built fees f eps r actual)

theorem layout : NativeCappedTemporalLayout.Layout bankSlots (code).depth (code).program handleAt := by
  let lookup := NativeColdGeometry.read (bankSlots).names
  let v := NativeColdGeometry.build rad lookup none 0 0 clock positive
  let book := NativeColdOffsets.build h v.nextNode (NativeColdAuxiliary.root v.view)
  have found := built fees f eps r actual
  change (do let p ← NativeColdBuild.fromView tape book v.nextNode v.view
             pure (⟨v.nextNode,book.leaders,p⟩ : NativeColdBuild.Prepared _ _ _ clock))=some code at found
  cases compiled : NativeColdBuild.fromView tape book v.nextNode v.view with
  | none => simp [compiled] at found
  | some pr =>
    rw [compiled] at found
    rw [←Option.some.inj found]
    have valid := NativeColdRegistration.registered rad lookup none 0 0 clock positive
    have count := (NativeColdGeometry.measured rad lookup none 0 0 clock positive).1
    have ready := NativePacketReady.materialized lookup source radius legs v.view valid
      (n:=v.nextNode) (by simpa using count.ge)
    apply NativeCappedMemoryLayout.fromView bankSlots source radius legs rad (NativePhysicalReserveTable.nonnegative legs prior tag)
      v.nextNode v.nextNode v.view tape valid ready (by simpa using count.ge) (by simpa using count.ge)
      ((NativeRetimePayment.size fit).le.trans (Nat.le_of_lt Nat.lt_log2_self)) handleAt
      (numbered fees f eps r actual) compiled
    intro i a got
    rw [NativeRetimePayment.size fit]
    by_contra! padding
    have none_ := NativeColdLeaves.virtual prior tag i padding
    cases none_.symm.trans got

end UndirectedSSSP.NativeMountedCopyRecords

import NativeCappedBuildTotal
import NativeCappedMemory

/-! Total compilation for the materialized geometry, including the
actual twice-relocated memory jobs. The only runtime validation branches
are discharged from the same registered source view and its real packet
table. The fallback handle is used only to define the table off-roster. -/

noncomputable section
set_option maxHeartbeats 1900000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeCappedPrepared

open scoped NNReal
open NativeColdGeometry (View Tree)
open NativeClockGaps (Anchors Leg)
open NativeColdBuild (Packet Prepared)
open NativeColdRegistration (Valid)
open NativePacketReady (Ready)
open NativeCappedSentinels (Tagged)
open NativeClockBlueprint (size)
open OriginalOutput (Graph)
open OrderedCuts (rank)
variable {A V I : Type} {G : Graph V ℝ≥0 I} {pts : Anchors A V}
variable (read : Nat → Option A) (fallback : A) (spare : Nat → ℝ≥0) (paths : ∀a b,Leg G pts a b)

theorem accepted (reserve : Nat → ℝ) (h n k : Nat) {t : Tree} (v : View A none t)
    (table : Array (Option (Packet G pts))) (valid : Valid read reserve 0 0 v)
    (ready : Ready read fallback spare paths table v) (depth : size t≤k) (ids : size t≤n) (tape : rank.lpack t≤2^h) :
    (NativeColdBuild.fromView table (NativeColdOffsets.build h n (NativeColdAuxiliary.root v)) k v).isSome := by
  let bank := NativeColdOffsets.build h n (NativeColdAuxiliary.root v)
  have stored (i : Nat) (ok : i<n) (j : Nat) (mem : Tagged (.sentinel i j) v) : (bank.stops[i]?.join).isSome :=
    NativeCappedSentinels.stored h n v ⟨i,ok⟩ j mem
  cases v with
  | quiet t => cases k <;> rfl
  | real b node row a => cases k <;> rfl
  | clock w pos radius j band l r =>
    let head := NativeColdFrontier.Head.clock w pos radius j band l r
    have fit := valid.2.2.2.1
    have upper : band.last<2^h := fit.2.2.1.trans_le (by simpa using tape)
    exact NativeCappedBuildTotal.node read fallback spare paths table reserve _ _ n stored k head (NativeColdBuild.full h)
      (p:=none) valid ready (fun _ hit => hit) depth (by simpa using ids)
      ⟨Nat.zero_le _,by change band.last≤2^h-1;omega⟩

def packets (fallback : A) (spare : Nat → ℝ≥0) (paths : ∀a b,Leg G pts a b) (reserve : Nat → ℝ)
    (names : Vector (Option A) (2^h)) (t : Tree) (positive : CompleteNativeGrid.PositiveWidths t) :=
  let lookup := NativeColdGeometry.read names
  let geom := NativeColdGeometry.build reserve lookup none 0 0 t positive
  (NativePhysicalPacketTable.build lookup fallback spare paths geom.nextNode geom.view).toArray

theorem built (reserve : Nat → ℝ) (names : Vector (Option A) (2^h)) (t : Tree) (positive : CompleteNativeGrid.PositiveWidths t)
    (tape : rank.lpack t≤2^h) :
    (NativeColdBuild.build (packets fallback spare paths reserve names t positive) reserve names t positive).isSome := by
  let read := NativeColdGeometry.read names
  let geom := NativeColdGeometry.build reserve read none 0 0 t positive
  let bank := NativeColdOffsets.build h geom.nextNode (NativeColdAuxiliary.root geom.view)
  let table := packets fallback spare paths reserve names t positive
  have valid := NativeColdRegistration.registered reserve read none 0 0 t positive
  have enough : size t=geom.nextNode := (by simpa [geom] using (NativeColdGeometry.measured reserve read none 0 0 t positive).1.symm)
  have ready := NativePacketReady.materialized read fallback spare paths geom.view valid (n:=geom.nextNode) (by omega)
  obtain ⟨code,yes⟩ := Option.isSome_iff_exists.mp
    (accepted read fallback spare paths reserve h geom.nextNode geom.nextNode geom.view table valid ready enough.le enough.le tape)
  change (do let code ← NativeColdBuild.fromView table bank geom.nextNode geom.view
             pure (⟨geom.nextNode,bank.leaders,code⟩ : Prepared G pts h t)).isSome
  have at_ : NativeColdBuild.fromView table bank geom.nextNode geom.view=some code := yes
  rw [at_];rfl

open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
variable {n m : Nat} {s : Fin n} {es : InputEdges n m ℝ≥0} {mask : SourceMask es s}
variable (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ) (slot : Fin (capacity q D))
local notation "graph" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "anchors" => NativeCappedMemory.anchors q p D
local notation "L" => NativeMemoryRegistration.raw q p D δ ε slot
local notation "H" => Handle q D

theorem memory (spare : Nat → ℝ≥0) (roads : ∀a b,Leg graph anchors a b) (reserve : Nat → ℝ)
    (j : NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count) (listed : j∈(L).jobs) :
    let slots := NativeColdMount.slots q p D δ ε slot j listed
    let widths := NativeClockMemory.positive q p D δ ε slot j listed
    let table := packets (L).source spare roads reserve slots.names j.original.tree widths
    (NativeCappedMemory.prepare q p D δ ε slot table reserve j listed).isSome := by
  intro slots widths table
  exact built (L).source spare roads reserve slots.names j.original.tree widths (Nat.le_of_lt Nat.lt_log2_self)

end UndirectedSSSP.NativeCappedPrepared

import NativeMemoryCertificateRouter
import NativeGraftCombinedMetric

/-! Route actual copy keys through the original-slot injection into
the combined physical certificate. Build one canonical atomic bank for
the supplied bucket limit and clock factor and share it across queries. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
namespace UndirectedSSSP.NativeGraftPhysicalRouter
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeGraftCombinedNames (Count)
open NativeGraftInnerSources (old Shape)
open NativeCertificateRouter (Quote Fits)
open NativeClockGaps (Leg)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
variable (q : mask.Quotient) (p : NativeGroupedSolve.Parameters) (D : NativeMemoryJobs.Forest q.addresses.size)
local notation "H" => NativeMemoryJobs.Handle q D
local notation "G" => OriginalRows.graph (HardeningPipeline.edges q.numerical)
local notation "pts" => NativeCappedMemory.anchors q p D

def canonical (limit : Nat) (ε : ℝ≥0) :=
  let setup := NativeVariableCenters.prepare q (seed q limit) (back q limit)
  let index := NativeAtomCapIndex.build q limit
  NativeAtomBank.build q limit setup index ε

def source (a : H) := (NativeMemoryCertificateRouter.source q D a).map (old q)
variable {limit : Nat} {ε : ℝ≥0}
  {setup : NativeVariableCenters.Prepared q (seed q limit) (back q limit)}
  {index : NativeAtomCapIndex.Compiled q limit} (b : NativeAtomBank.Bank q limit setup index ε)
variable (eps : 0<ε) (fallback : ∀a c : NativeMemoryJobs.Handle q D,Leg (OriginalRows.graph (HardeningPipeline.edges q.numerical)) (NativeCappedMemory.anchors q p D) a c)
local notation "state" => NativeGraftCombinedRoster.state b
local notation "valid" => NativeGraftCombinedRoster.valid b eps
local notation "legs" => NativeGraftCombinedMetric.legs b eps

def quote : (a c : H)→NativeCertificateRouter.Quote G (pts) a c :=
  NativeCertificateRouter.build (state) (valid) (fun f => f.id) (legs)
    (fun _ _ held _ mem => Classical.choose_spec (NativeGraftCombinedMetric.physical b eps held mem))
    (source q D) fallback

theorem select (a c : H) {x y : Fin (Count q)} (left : source q D a=some x) (right : source q D c=some y)
    (fitA : Fits (source:=NativeGraftCombinedNames.points q) (points:=pts) a x)
    (fitC : Fits (source:=NativeGraftCombinedNames.points q) (points:=pts) c y) {r} {t : Shape q}
    (held : (state).trees.get r=some t) (atX : x∈t.leaves) (atY : y∈t.leaves) :
    (quote q p D b eps fallback a c).amount=NativeGraftCombinedMetric.query b eps x y :=
  NativeCertificateRouter.local_price (state) (valid) (fun f => f.id) (legs)
    (fun _ _ stored _ mem => Classical.choose_spec (NativeGraftCombinedMetric.physical b eps stored mem))
    (source q D) fallback a c x y left right fitA fitC t r held atX atY

def run (limit : Nat) (ε : ℝ≥0) : (a c : H)→NativeCertificateRouter.Quote G (pts) a c :=
  if pos : 0<ε then quote q p D (canonical q limit ε) pos fallback
  else fun a c => ⟨(fallback a c).horizontal+(fallback a c).vertical,⟨fallback a c,rfl⟩⟩

theorem installed (limit : Nat) (ε : ℝ≥0) (pos : 0<ε) :
    run q p D fallback limit ε=quote q p D (canonical q limit ε) pos fallback := by
  rw [run,dite_eq_left pos]

end UndirectedSSSP.NativeGraftPhysicalRouter

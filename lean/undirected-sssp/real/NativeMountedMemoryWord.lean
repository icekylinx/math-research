import NativeMountedMemoryDirectory
import NativeMountedMemoryWriters
import NativeMountedSelectedWord

/-! Selected numbered words dispatch through the real doubled writer bank.
The source of the next letter is exactly the previous receiver in the
compiled role directory, even when an administrative turn intervenes. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedMemoryWord
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank Entry)
open NativeGraftedClocks (Root Forest)
open NativeMemoryGraft (Fees)
open NativeMountedMemoryDirectory (Paid)
open NativeMountedMemoryWriters (Record)
open NativeZeroGraft (plain item)
open NativeAtomCopyDispatch (digit)
open MarkTree (Site)
open OrderedCuts (permits)
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}
variable (fees : Fees q ε) (f : Forest bank) (eps : 0<ε) (η : ℝ)
local notation "G" => NativeGroupedSolve.geometry q (NativeRadialCompiler.parameters q.addresses.size)
local notation "P" => (NativeRadialCompiler.parameters q.addresses.size).guard
variable (e : Entry q limit p index ε)
local notation "cache" => e.out.base.cache
local notation "inlet" => NativeAtomServiceGraph.entrance cache
local notation "E" => NativeAtomServiceGraph.localGraph cache (ε/65)
local notation "conn" => NativeAtomServiceGraph.connected cache (ε/65)
local notation "src" => inlet e.out.piece.atom.anchor
local notation "j" => (NativeAtomOrdinaryWord.scale q).rank
local notation "rows" => (cache).short
local notation "wires" => NativeSubatomProgram.rows E conn src j
local notation "name" => e.out.piece.block.names.get

local notation "Port" => NativeWideDefining.Vertex q × Fin 4

inductive Walk : Port → Port → List (Fin (rows).length) → Prop where
  | nil (x) : Walk x x []
  | turn {u v w ids} : Walk u v ids → v.1=w.1 → Paid fees f eps 0 v w → Walk u w ids
  | write {u ids} (k : Fin (rows).length) (a b : Fin 4)
      (payment : Paid fees f eps (((rows).get k).demand.fee ε P (NativeRoles.table G))
        (name ((rows).get k).fromPort,a) (name ((rows).get k).toPort,b))
      (stored : Record fees f eps η ((rows).get k).demand
        (payment.route fees f eps ((rows).get k).demand ((rows).get k).fromRole ((rows).get k).toRole))
      (before : Walk u (name ((rows).get k).fromPort,a) ids) : Walk u (name ((rows).get k).toPort,b) (ids++[k])

local notation "memory" => NativeMountedCopyMemory.forest fees f eps
local notation "point" => NativeMarkedFiberJobs.location (memory).count (memory).names (memory).fallback
local notation "copyOf" => NativeMountedMemoryDirectory.copy fees f eps
local notation "liveAt" => NativeMarkedFiberJobs.live (memory).count (memory).names
local notation "request" => fun k : Fin (rows).length => ((rows).get k).demand.fee ε P (NativeRoles.table G)

private theorem raise_ {ts : Nat→NativeCappedForest.ClockTree} (x y : OrderedCuts.Location ts) {a b : ℝ} (a0 : 0≤a) (le : a≤b)
    (ok : NativeOldRegistration.test a x y=true) : NativeOldRegistration.test b x y=true := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨rootB,y⟩
  by_cases same : i=rootB
  · subst rootB
    have low : NativeOldRegistration.localTest a x y=true := by simpa [NativeOldRegistration.test] using ok
    have high := (NativeOldRegistration.localTest_barrier (a0.trans le) x y).mpr (((NativeOldRegistration.localTest_barrier a0 x y).mp low).trans le)
    simpa [NativeOldRegistration.test] using high
  · simpa only [NativeOldRegistration.test,dite_eq_right same] using ok

private theorem merge {price : ℝ} {u v w : Port}
    (left : NativeOldRegistration.test price (point (copyOf u)) (point (copyOf v))=true)
    (right : NativeOldRegistration.test price (point (copyOf v)) (point (copyOf w))=true) :
    NativeOldRegistration.test price (point (copyOf u)) (point (copyOf w))=true := by
  let shape := fun i => (NativeMountedCopyMemory.atRoot (NativeMountedCopyMemory.pieces fees f eps) i).shape
  exact (NativeOldRegistration.test_exact shape ..).mpr (OrderedCuts.pair_trans
    ((NativeOldRegistration.test_exact shape ..).mp left) ((NativeOldRegistration.test_exact shape ..).mp right))

theorem endpoints {u v ids} (w : Walk fees f eps η e u v ids) :
    (liveAt (copyOf u)=true ↔ liveAt (copyOf v)=true) ∧ (ids≠[] → liveAt (copyOf v)=true) := by
  induction w with
  | nil => exact ⟨Iff.rfl,fun bad => (bad rfl).elim⟩
  | turn prev same paid ih => exact ⟨⟨fun _ => paid.last,fun _ => ih.1.mpr paid.first⟩,fun _ => paid.last⟩
  | write k a b paid stored prev ih => exact ⟨⟨fun _ => paid.last,fun _ => ih.1.mpr paid.first⟩,fun _ => paid.last⟩

theorem compact {u v ids} (w : Walk fees f eps η e u v ids) (price : ℝ) (nonnegative : 0≤price)
    (covers : ∀k∈ids,request k≤price) : NativeOldRegistration.test price (point (copyOf u)) (point (copyOf v))=true := by
  induction w with
  | nil =>
    let z := point (copyOf u)
    let shape := fun i => (NativeMountedCopyMemory.atRoot (NativeMountedCopyMemory.pieces fees f eps) i).shape
    exact (NativeOldRegistration.test_exact shape price z z).mpr (.inr ⟨rfl,le_rfl⟩)
  | turn on same step ih => exact merge fees f eps (ih covers) (raise_ _ _ le_rfl nonnegative step.transfer)
  | write k a b paid stored prev ih =>
    have positive : 0≤request k := (mul_nonneg (by positivity) (NativeWideRows.outerPrice q 4 ((rows).get k).demand).coe_nonneg).trans
      (NativePlanningMetric.permitted q (ε:ℝ) ε.coe_nonneg ((rows).get k).demand)
    exact merge fees f eps (ih (fun a h => covers a (List.mem_append_left _ h)))
      (raise_ _ _ positive (covers k (by simp)) paid.transfer)

theorem numbered (i : Fin f.roots.size) (z : Site (plain f.roots[i].shell)) (hit : (item f.roots[i].shell z).cell=some e)
    (cp : 0<e.out.value)
    (mode : NativeLocalModes.mode (NativeAtomServiceGraph.block e.out.base.cache).size (NativeAtomOrdinaryWord.scale q).rank=.recursive)
    (nonnegative : 0≤η) {x y ids} (sent : NativeAtomCopyRuns.Sent e j x y ids)
    (s₀ : Fin e.out.piece.block.size) (start : x.site=inlet s₀) :
    ∃d,y.site=inlet d ∧ Walk fees f eps η e (name s₀,digit x) (name d,digit y) ids := by
  induction sent generalizing s₀ with
  | nil => exact ⟨s₀,start,.nil _⟩
  | @turn a ids sent saved code ih =>
    obtain ⟨d,where_,walk⟩ := ih s₀ start
    obtain ⟨k,found⟩ := List.mem_iff_get.mp saved
    obtain ⟨step⟩ := NativeMountedFreeTurns.inner fees f eps f.roots[i] (f.member i) z e hit cp mode k d
      (by simpa only [found] using code) (by simpa only [found] using where_)
    obtain ⟨l,h,atL,atH,forward⟩ := step
    rw [found] at atL atH
    have same : a.tail.site=a.head.site := by
      rcases NativeSubatomGateGeometry.physical E conn src j a saved with zero|⟨_,mark,_⟩
      · exact zero.2
      · rw [code] at mark;contradiction
    exact ⟨d,same.symm.trans where_,.turn walk rfl (NativeMountedMemoryDirectory.seated fees f eps i l h atL atH forward)⟩
  | @write a ids k sent saved code from_ to_ listed ih =>
    obtain ⟨d,where_,walk⟩ := ih s₀ start
    obtain ⟨slot,found⟩ := List.mem_iff_get.mp saved
    obtain ⟨step⟩ := NativeMountedCopySeats.short fees f eps f.roots[i] (f.member i) z e hit cp mode slot k
      (by simpa only [found] using code) (by simpa only [found] using from_) (by simpa only [found] using to_)
    obtain ⟨l,h,atL,atH,forward,_⟩ := step
    rw [found] at atL atH
    have booked := NativeMountedMemoryDirectory.seated fees f eps i l h atL atH forward
    have same : d=((rows).get k).fromPort := by
      have mapped := congrArg (NativeAtomOrdinaryOffers.port cache) (where_.symm.trans from_)
      simpa only [NativeAtomOrdinaryOffers.native] using mapped
    let o := (rows).get k
    exact ⟨_,to_,.write k _ _ booked
      (NativeMountedMemoryWriters.record fees f eps η nonnegative o.demand o.generated
        (booked.route fees f eps o.demand o.fromRole o.toRole)) (same ▸ walk)⟩

theorem selected_digit (i : Fin f.roots.size) (z : Site (plain f.roots[i].shell)) (hit : (item f.roots[i].shell z).cell=some e)
    (cp : 0<e.out.value)
    (mode : NativeLocalModes.mode (NativeAtomServiceGraph.block e.out.base.cache).size (NativeAtomOrdinaryWord.scale q).rank=.recursive)
    (nonnegative : 0≤η) (dist : Fin q.addresses.size→ℝ≥0)
    (metric : ∀x,OriginalOutput.IsDistance (NativeSelectedPaths.graph q.numerical) q.source x (dist x))
    (v : Nat→Fin e.out.piece.block.size) (ids : Nat→Fin (rows).length) (N : Nat)
    (occurs : ∀k<N,(rows)[ids k].fromPort=v k ∧ (rows)[ids k].toPort=v (k+1) ∧
      NativeDemandWords.Selected G dist P (rows)[ids k].demand) (nonempty : 0<N) :
    ∃d,d∈(NativeOrdinaryGraftedService.field (item f.roots[i].shell z)).digits (name (v N)) ∧
      Walk fees f eps η e (name (v 0),0) (name (v N),d) (LocalWords.slice ids 0 N) := by
  obtain ⟨y,finish,legal,sent⟩ := NativeAtomCopyRuns.selected e dist metric v ids N occurs nonempty mode
  obtain ⟨d,eq,walk⟩ := numbered fees f eps η e i z hit cp mode nonnegative sent (v 0) rfl
  have same : d=v N := by
    have mapped := congrArg (NativeAtomOrdinaryOffers.port cache) (eq.symm.trans finish)
    simpa only [Function.comp_apply,NativeAtomOrdinaryOffers.native] using mapped
  refine ⟨_,?_,same ▸ walk⟩
  rw [NativeOrdinaryGraftedDispatch.chosen _ z e hit cp mode]
  exact NativeOrdinaryGraftedService.slot_legal e cp (v N) y finish legal

theorem selected (i : Fin f.roots.size) (z : Site (plain f.roots[i].shell)) (hit : (item f.roots[i].shell z).cell=some e)
    (cp : 0<e.out.value)
    (mode : NativeLocalModes.mode (NativeAtomServiceGraph.block e.out.base.cache).size (NativeAtomOrdinaryWord.scale q).rank=.recursive)
    (nonnegative : 0≤η) (dist : Fin q.addresses.size→ℝ≥0)
    (metric : ∀x,OriginalOutput.IsDistance (NativeSelectedPaths.graph q.numerical) q.source x (dist x))
    (v : Nat→Fin e.out.piece.block.size) (ids : Nat→Fin (rows).length) (N : Nat)
    (occurs : ∀k<N,(rows)[ids k].fromPort=v k ∧ (rows)[ids k].toPort=v (k+1) ∧
      NativeDemandWords.Selected G dist P (rows)[ids k].demand) (nonempty : 0<N) :
    ∃d,Walk fees f eps η e (name (v 0),0) (name (v N),d) (LocalWords.slice ids 0 N) := by
  obtain ⟨d,_,walk⟩ := selected_digit fees f eps η e i z hit cp mode nonnegative dist metric v ids N occurs nonempty
  exact ⟨d,walk⟩

end UndirectedSSSP.NativeMountedMemoryWord

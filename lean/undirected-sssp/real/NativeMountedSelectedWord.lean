import NativeMountedCopyUniqueness
import NativeMountedFreeTurns

/-! Selected numbered words execute on the distinct physical leaves installed
in the buffered shell. Consecutive launches use the very same receiver. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedSelectedWord
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared)
open NativeAtomBank (Bank Entry)
open NativeGraftedClocks (Root Forest)
open NativeMemoryGraft (Fees)
open NativeZeroGraft (plain item)
open NativeAtomCopyDispatch (digit)
open MarkTree (Site)
open OrderedCuts (permits)
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}
variable (fees : Fees q ε) (f : Forest bank) (eps : 0<ε) (r : Root bank)
local notation "T" => NativeMountedExteriorInstall.install f eps r
local notation "clock" => NativeMountedCopyFibers.tree fees T
local notation "tag" => NativeMountedCopyFibers.named fees T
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

inductive Walk : Site clock → Site clock → List (Fin (rows).length) → Prop where
  | nil (x) : Walk x x []
  | turn {u v w ids} : Walk u v ids → permits 0 v w → Walk u w ids
  | original {u v w ids} (k : Fin (rows).length) : Walk u v ids →
      permits (((rows).get k).demand.fee ε P (NativeRoles.table G)) v w → Walk u w (ids++[k])

variable (actual : r.raw∈NativeBufferedForest.run q limit) (z : Site (plain r.shell))
  (hit : (item r.shell z).cell=some e) (cp : 0<e.out.value)
  (mode : NativeLocalModes.mode (NativeAtomServiceGraph.block e.out.base.cache).size (NativeAtomOrdinaryWord.scale q).rank=.recursive)
include actual hit cp mode
theorem numbered {x y ids} (sent : NativeAtomCopyRuns.Sent e j x y ids)
    (s₀ : Fin e.out.piece.block.size) (start : x.site=inlet s₀)
    (legal : LocalCopies.legal (NativeSubatomProgram.grid E conn src j) x) :
    ∃d, y.site=inlet d ∧ ∃u v,tag u=some (name s₀,digit x) ∧ tag v=some (name d,digit y) ∧
      Walk fees f eps r e u v ids := by
  induction sent generalizing s₀ with
  | nil =>
    have saved := NativeOrdinaryGraftedDispatch.occupied r z e hit cp mode actual T s₀ x start legal
    obtain ⟨i,hi⟩ := NativeMountedCopySeats.seat fees f eps r _ _ _ saved
    have one := (NativeMountedCopyFibers.original fees T _ i).2.trans (congrArg some hi)
    exact ⟨s₀,start,_,_,one,one,.nil _⟩
  | @turn a ids sent saved code ih =>
    obtain ⟨d,where_,u,v,first,last,walk⟩ := ih s₀ start
    obtain ⟨i,found⟩ := List.mem_iff_get.mp saved
    obtain ⟨step⟩ := NativeMountedFreeTurns.inner fees f eps r actual z e hit cp mode i d
      (by simpa only [found] using code) (by simpa only [found] using where_)
    obtain ⟨L₀,R₀,left,right,forward⟩ := step
    rw [found] at left right
    have eq := NativeMountedCopyUniqueness.sole r fees T actual v L₀ _ last left
    have same : a.tail.site=a.head.site := by
      rcases NativeSubatomGateGeometry.physical E conn src j a saved with zero|⟨k,mark,_⟩
      · exact zero.2
      · rw [code] at mark;contradiction
    exact ⟨d,same.symm.trans where_,u,R₀,first,right,.turn walk (eq.symm ▸ forward)⟩
  | @write a ids k sent saved code L R listed ih =>
    obtain ⟨d,where_,u,v,first,last,walk⟩ := ih s₀ start
    obtain ⟨i,found⟩ := List.mem_iff_get.mp saved
    obtain ⟨step⟩ := NativeMountedCopySeats.short fees f eps r actual z e hit cp mode i k
      (by simpa only [found] using code) (by simpa only [found] using L) (by simpa only [found] using R)
    have same : d=((rows).get k).fromPort := by
      have mapped := congrArg (NativeAtomOrdinaryOffers.port cache) (where_.symm.trans L)
      simpa only [NativeAtomOrdinaryOffers.native] using mapped
    obtain ⟨L₀,R₀,left,right,paid,_⟩ := step
    rw [found,←same] at left
    rw [found] at right
    have eq := NativeMountedCopyUniqueness.sole r fees T actual v L₀ _ last left
    exact ⟨_,R,u,R₀,first,right,.original k walk (eq.symm ▸ paid)⟩

theorem selected (dist : Fin q.addresses.size→ℝ≥0)
    (metric : ∀x,OriginalOutput.IsDistance (NativeSelectedPaths.graph q.numerical) q.source x (dist x))
    (v : Nat→Fin e.out.piece.block.size) (ids : Nat→Fin (rows).length) (N : Nat)
    (occurs : ∀i<N,(rows)[ids i].fromPort=v i ∧ (rows)[ids i].toPort=v (i+1) ∧
      NativeDemandWords.Selected G dist P (rows)[ids i].demand) (nonempty : 0<N) :
    ∃d u w,tag u=some (name (v 0),0) ∧ tag w=some (name (v N),d) ∧ Walk fees f eps r e u w (LocalWords.slice ids 0 N) := by
  obtain ⟨y,finish,_,sent⟩ := NativeAtomCopyRuns.selected e dist metric v ids N occurs nonempty mode
  obtain ⟨d,eq,u,w,first,last,walk⟩ := numbered fees f eps r e actual z hit cp mode sent (v 0) rfl (LocalCopies.native_legal _ _ _)
  have same : d=v N := by
    have mapped := congrArg (NativeAtomOrdinaryOffers.port cache) (eq.symm.trans finish)
    simpa only [Function.comp_apply,NativeAtomOrdinaryOffers.native] using mapped
  exact ⟨_,u,w,first,same ▸ last,walk⟩

end UndirectedSSSP.NativeMountedSelectedWord

import NativeMountedMemoryWord
import NativeMountedMemoryExterior

/-! Every actual selected wide occurrence admits a real copied writer
from its native inner digit. A short local occurrence is identified by
its preserved original ordinal inside the active recursive pocket. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedMemorySteps
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeShadowSeeds (seed back)
open NativeVariableCenters (Prepared Operation)
open NativeAtomBank (Bank Entry)
open NativeGraftedClocks (Forest)
open NativeMemoryGraft (Fees)
open NativeWideDefining (Vertex role)
open NativeZeroGraft (plain item)
open NativeOrdinaryGraftedService (field address)
open NativeMountedCopyMemory (Piece pieces atRoot)
open NativeGraftMoves (Port)
open NativeMountedMemoryCoverage (Routed)
open NativeMountedMemoryDirectory (Paid copy)
open NativeMountedMemorySlotBounds (label)
open NativeOldRegistration (Demand)
open OrderedCuts (rank permits)
open MarkTree (Site)
set_option quotPrecheck false
set_option maxHeartbeats 750000

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} {bank : Bank q limit p index ε}
variable (fees : Fees q ε) (f : Forest bank) (eps : 0<ε)
local notation "N" => q.addresses.size
local notation "D" => NativeMountedCopyMemory.forest fees f eps
local notation "par" => NativeRadialCompiler.parameters N
local notation "T" => NativeRoles.table (NativeGroupedSolve.geometry q par)
local notation "roads" => NativeMountedExteriorInstall.install f eps
local notation "geom" => NativeGroupedSolve.geometry q par
local notation "G" => NativeWideRows.edges q 4
local notation "whole" => NativeWideBlocks.bank G (NativeWideRows.mesh q 4) (NativeWideRows.macroRow q)

theorem numbered (e : Entry q limit p index ε) (o : Operation q) (issued : o∈NativeVariableCenters.occurrences q)
    (a : o.fromPort∈e.tree.leaves) (b : o.toPort∈e.tree.leaves) :
    ∃w∈e.out.piece.atom.rows,w.demand=o.demand ∧ e.out.piece.block.names.get w.fromPort=o.fromPort ∧
      e.out.piece.block.names.get w.toPort=o.toPort := by
  rcases e with ⟨r,t,stored,out,found⟩
  subst out
  exact NativeVariableCenters.covered q p r t stored o issued ⟨a,b⟩

theorem reset (i : Fin f.roots.size) (z : Site (plain f.roots[i].shell))
    (e : Entry q limit p index ε) (active : (item f.roots[i].shell z).cell=some e) (pos : 0<e.out.value)
    (mode : NativeLocalModes.mode (NativeAtomServiceGraph.block e.out.base.cache).size (NativeAtomOrdinaryWord.scale q).rank=.recursive)
    {w} (saved : w∈e.out.piece.atom.rows) (long : w∉e.out.base.cache.short) (d : Fin 4)
    (legal : d∈(field (item f.roots[i].shell z)).digits (e.out.piece.block.names.get w.fromPort)) :
    Paid fees f eps (w.demand.fee ε (par).guard T) (e.out.piece.block.names.get w.fromPort,d)
      (e.out.piece.block.names.get w.toPort,0) := by
  let inlet := NativeAtomServiceGraph.entrance e.out.base.cache
  let a := NativeOrdinaryGraftedService.inner (inlet w.fromPort) d
  rw [NativeOrdinaryGraftedDispatch.chosen _ z e active pos mode] at legal
  have valid := of_decide_eq_true (List.mem_filter.mp legal).2
  rw [e.out.piece.block.index_name] at valid
  obtain ⟨step⟩ := NativeMountedCopySeats.reset fees f eps f.roots[i] (f.member i) z e active pos mode saved long a rfl valid
  have paid := NativeMountedMemoryDirectory.seated fees f eps i step.from_ step.target step.left step.right step.paid
  have decode (u : Fin (NativeAtomServiceGraph.block e.out.base.cache).size) (j : Fin 4) :
      NativeAtomCopyDispatch.digit (NativeOrdinaryGraftedService.inner u j)=j := by fin_cases j <;> rfl
  rw [←decode (inlet w.fromPort) d]
  exact paid

variable (η : ℝ) (nonnegative : 0≤η)
include nonnegative

theorem local_ (i : Fin f.roots.size) (z : Site (plain f.roots[i].shell))
    (e : Entry q limit p index ε) (active : (item f.roots[i].shell z).cell=some e) (pos : 0<e.out.value)
    (mode : NativeLocalModes.mode (NativeAtomServiceGraph.block e.out.base.cache).size (NativeAtomOrdinaryWord.scale q).rank=.recursive)
    (o : Operation q) (issued : o∈NativeVariableCenters.occurrences q)
    (src : NativeShadowGroups.embed q o.fromPort∈(item f.roots[i].shell z).raw.leaves)
    (dst : NativeShadowGroups.embed q o.toPort∈(item f.roots[i].shell z).raw.leaves)
    (dist : Fin N→ℝ≥0) (metric : ∀x,OriginalOutput.IsDistance (NativeSelectedPaths.graph q.numerical) q.source x (dist x))
    (selected : NativeDemandWords.Selected geom dist (par).guard o.demand) :
    ∃d,Paid fees f eps (o.demand.fee ε (par).guard T) (o.fromPort,0) (o.toPort,d) := by
  let r := f.roots[i]
  let pocket := item r.shell z
  have on : NativeAtomPockets.chosen bank pocket.raw=some e := pocket.stored.symm.trans active
  have kept := r.kept (f.member i) z
  obtain ⟨w,saved,num,left,right⟩ := numbered e o issued
    (NativeAtomPockets.contains bank pocket.raw kept on _ src) (NativeAtomPockets.contains bank pocket.raw kept on _ dst)
  let cache := e.out.base.cache
  let name := e.out.piece.block.names.get
  let shorts := cache.short
  by_cases short : w∈shorts
  · obtain ⟨k,atK⟩ := List.mem_iff_get.mp short
    let vertices := fun n : Nat => if n=0 then w.fromPort else w.toPort
    let ids := fun _ : Nat => k
    have every (t : Nat) (less : t<1) : (shorts[ids t]).fromPort=vertices t ∧
        (shorts[ids t]).toPort=vertices (t+1) ∧ NativeDemandWords.Selected geom dist (par).guard (shorts[ids t]).demand := by
      obtain rfl : t=0 := by omega
      change (shorts.get k).fromPort=vertices 0 ∧ (shorts.get k).toPort=vertices 1 ∧ NativeDemandWords.Selected geom dist (par).guard (shorts.get k).demand
      rw [atK,num]
      exact ⟨rfl,rfl,selected⟩
    obtain ⟨d,walk⟩ := NativeMountedMemoryWord.selected fees f eps η e i z active pos mode nonnegative dist metric
      vertices ids 1 every (by decide)
    change NativeMountedMemoryWord.Walk fees f eps η e (name w.fromPort,0) (name w.toPort,d) [k] at walk
    let price := o.demand.fee ε (par).guard T
    have nn : 0≤price := (mul_nonneg (by positivity) (NativeWideRows.outerPrice q 4 o.demand).coe_nonneg).trans
      (NativePlanningMetric.permitted q (ε:ℝ) ε.coe_nonneg o.demand)
    have held := NativeMountedMemoryWord.endpoints fees f eps η e walk
    have last := held.2 (by simp)
    have transfer := NativeMountedMemoryWord.compact fees f eps η e walk price nn (fun j mem => by
      have same : j=k := List.mem_singleton.mp mem
      subst j
      change (shorts.get k).demand.fee _ _ _≤price
      rw [atK,num])
    refine ⟨d,?_⟩
    rw [←left,←right]
    exact ⟨held.1.mpr last,last,transfer⟩
  · refine ⟨0,?_⟩
    rw [←num,←left,←right]
    exact reset fees f eps i z e active pos mode saved short 0 (NativeMountedMemoryCoverage.native _ _)

theorem any (o : Operation q) (issued : o∈NativeVariableCenters.occurrences q)
    (dist : Fin N→ℝ≥0) (metric : ∀x,OriginalOutput.IsDistance (NativeSelectedPaths.graph q.numerical) q.source x (dist x))
    (selected : NativeDemandWords.Selected geom dist (par).guard o.demand) :
    ∃d,Paid fees f eps (o.demand.fee ε (par).guard T) (o.fromPort,0) (o.toPort,d) := by
  let x := NativeGraftMoves.place f o.fromPort
  let y := NativeGraftMoves.place f o.toPort
  by_cases apart : (x.root,rank x.pocket)≠(y.root,rank y.pocket)
  · exact ⟨0,NativeMountedMemoryExterior.transition fees f eps o issued x y 0 (NativeMountedMemoryCoverage.native _ _) apart⟩
  · have same := Classical.not_not.mp apart
    rcases x with ⟨i,u,src⟩
    rcases y with ⟨j,v,dst⟩
    obtain rfl : i=j := congrArg Prod.fst same
    obtain rfl : u=v := NativeFiberJobs.rank_injective _ (congrArg Prod.snd same)
    by_cases recursive : NativeMountedMemoryExterior.Recursive (item f.roots[i].shell u)
    · obtain ⟨e,found,pos,mode⟩ := recursive
      exact local_ fees f eps η nonnegative i u e found pos mode o issued src dst dist metric selected
    · exact ⟨0,NativeMountedMemoryExterior.base fees f eps i u o issued src dst recursive⟩

theorem writer (o : Operation q) (issued : o∈NativeVariableCenters.occurrences q)
    (dist : Fin N→ℝ≥0) (metric : ∀x,OriginalOutput.IsDistance (NativeSelectedPaths.graph q.numerical) q.source x (dist x))
    (selected : NativeDemandWords.Selected geom dist (par).guard o.demand) :
    ∃d,∃step : Paid fees f eps (o.demand.fee ε (par).guard T) (o.fromPort,0) (o.toPort,d),
      NativeMountedMemoryWriters.Record fees f eps η o.demand (step.route fees f eps o.demand o.fromRole o.toRole) := by
  obtain ⟨d,step⟩ := any fees f eps η nonnegative o issued dist metric selected
  exact ⟨d,step,NativeMountedMemoryWriters.record fees f eps η nonnegative o.demand o.generated _⟩

end UndirectedSSSP.NativeMountedMemorySteps

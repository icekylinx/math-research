import NativeMountedMemoryBlocks

/-! Classify each genuine occurrence of the wide physical lift using its
canonical root and pocket. Only a short edge of a positive recursive pocket
extends the pending protected block. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedMemoryTransitions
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
set_option maxHeartbeats 950000
set_option Elab.async false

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

open NativeMountedMemoryBlocks (Chunks Jump Patch Legal place)
open NativeMountedMemoryExterior (Recursive)
local notation "Request_" => Demand (HardeningPipeline.edges q.numerical)
local notation "Place" => (i : Fin f.roots.size) × Site (plain f.roots[i].shell)
local notation "fieldAt" => fun a : Place => field (item f.roots[a.1].shell a.2)
variable (η : ℝ) (dist : Fin q.addresses.size→ℝ≥0)
local notation "chunks" => Chunks fees f eps η dist
local notation "sel" => NativeDemandWords.Selected geom dist (par).guard
local notation "W" => NativeMountedMemoryRoutes.Route fees f eps η
variable (nonnegative : 0≤η)

private theorem basic (w : NativeGraftedClocks.Zone bank) (v : Vertex q) (basic_ : ¬Recursive w) :
    (field w).digits v=[0] := by
  cases hit : w.cell with
  | none => simp [field,hit]
  | some e =>
    by_cases cp : 0<e.out.value
    · have off : NativeLocalModes.mode (NativeAtomServiceGraph.block e.out.base.cache).size (NativeAtomOrdinaryWord.scale q).rank≠.recursive :=
        fun m => basic_ ⟨e,hit,cp,m⟩
      simp [field,hit,cp,off]
    · simp [field,hit,cp]

include nonnegative in
theorem writer (o : Operation q) (d : Fin 4) (bill : Paid fees f eps (o.demand.fee ε (par).guard T) (o.fromPort,d) (o.toPort,0)) :
    W (o.fromPort,d) (o.toPort,0) [o.demand] :=
  .row (.nil _) o.demand o.fromRole o.toRole bill
    (NativeMountedMemoryWriters.record fees f eps η nonnegative o.demand o.generated (bill.route fees f eps o.demand o.fromRole o.toRole))

include nonnegative in
theorem inside {flag u ops} (o : Operation q) (made : o∈NativeVariableCenters.occurrences q) (chosen : sel o.demand)
    (before : chunks flag u o.fromPort ops) (i : Fin f.roots.size) (z : Site (plain f.roots[i].shell))
    (left : (⟨i,z⟩ : Place)=place f o.fromPort) (right : (⟨i,z⟩ : Place)=place f o.toPort)
    (src : NativeShadowGroups.embed q o.fromPort∈(item f.roots[i].shell z).raw.leaves)
    (dst : NativeShadowGroups.embed q o.toPort∈(item f.roots[i].shell z).raw.leaves) :
    ∃end_,chunks end_ u o.toPort (ops++[o.demand]) := by
  let w := item f.roots[i].shell z
  by_cases complex : Recursive w
  · obtain ⟨e,on,pos,mode⟩ := complex
    let a : Patch f := ⟨⟨i,z⟩,e,on,pos,mode⟩
    have tagged : NativeAtomPockets.chosen bank w.raw=some e := w.stored.symm.trans on
    have kept := f.roots[i].kept (f.member i) z
    obtain ⟨op,actual,number,l,r⟩ := NativeMountedMemorySteps.numbered e o made
      (NativeAtomPockets.contains bank w.raw kept tagged _ src) (NativeAtomPockets.contains bank w.raw kept tagged _ dst)
    by_cases short : op∈e.out.base.cache.short
    · obtain ⟨k,atK⟩ := List.mem_iff_get.mp short
      have eq : (a.atom.out.base.cache.short.get k).demand=o.demand := by change (e.out.base.cache.short.get k).demand=_;rw [atK,number]
      have from_ : a.atom.out.piece.block.names.get (a.atom.out.base.cache.short.get k).fromPort=o.fromPort := by
        change e.out.piece.block.names.get (e.out.base.cache.short.get k).fromPort=_;rw [atK,l]
      have to_ : a.atom.out.piece.block.names.get (a.atom.out.base.cache.short.get k).toPort=o.toPort := by
        change e.out.piece.block.names.get (e.out.base.cache.short.get k).toPort=_;rw [atK,r]
      exact ⟨false,eq ▸ NativeMountedMemoryBlocks.add_short fees f eps η dist before a left right k from_ to_ (eq.symm ▸ chosen)⟩
    · refine ⟨true,.jump before ?_⟩
      intro d valid
      have licensed : d∈(field w).digits o.fromPort := by change d∈(fieldAt (place f o.fromPort)).digits _ at valid;rw [←left] at valid;exact valid
      have payment := NativeMountedMemorySteps.reset fees f eps i z e on pos mode actual short d (l.symm ▸ licensed)
      rw [number,l,r] at payment
      exact writer fees f eps η nonnegative o d payment
  · refine ⟨true,.jump before ?_⟩
    intro d valid
    change d∈(fieldAt (place f o.fromPort)).digits _ at valid
    rw [←left] at valid
    have native : d=0 := List.mem_singleton.mp ((basic w o.fromPort complex) ▸ valid)
    obtain rfl := native
    exact writer fees f eps η nonnegative o 0 (NativeMountedMemoryExterior.base fees f eps i z o made src dst complex)

include nonnegative in
theorem numbered {flag u ops} (o : Operation q) (made : o∈NativeVariableCenters.occurrences q) (chosen : sel o.demand)
    (before : chunks flag u o.fromPort ops) : ∃end_,chunks end_ u o.toPort (ops++[o.demand]) := by
  let x := NativeGraftMoves.place f o.fromPort
  let y := NativeGraftMoves.place f o.toPort
  by_cases apart : (x.root,rank x.pocket)≠(y.root,rank y.pocket)
  · refine ⟨true,.jump before ?_⟩
    intro d legal
    exact writer fees f eps η nonnegative o d (NativeMountedMemoryExterior.transition fees f eps o made x y d legal apart)
  · have keyL : (⟨x.root,x.pocket⟩ : Place)=place f o.fromPort := rfl
    have keyR : (⟨y.root,y.pocket⟩ : Place)=place f o.toPort := rfl
    have same := Classical.not_not.mp apart
    rcases x with ⟨i,z,src⟩
    rcases y with ⟨j,t,dst⟩
    obtain rfl : i=j := congrArg Prod.fst same
    obtain rfl : z=t := NativeFiberJobs.rank_injective _ (congrArg Prod.snd same)
    exact inside fees f eps η dist nonnegative o made chosen before i z keyL keyR src dst

theorem turn {flag u ops} (x y : LocalCopies.Copy (8*N))
    (move : (⟨x,none,y⟩ : NativeWideDefining.Row q)∈LocalCopies.switches (NativeWideRows.mesh q 4))
    (before : chunks flag u (NativeWideBlocks.index x) ops) : chunks true u (NativeWideBlocks.index y) ops := by
  let src := NativeWideBlocks.index x
  let dst := NativeWideBlocks.index y
  have same : NativeOldRegistration.base (role q src)=NativeOldRegistration.base (role q dst) := by
    simp only [src,dst,role,NativeWideBlocks.decode_index];rw [(NativeSwitchBlocks.turn (NativeWideRows.mesh q 4) move).2.2]
  have exit_ : Jump fees f eps η src dst [] := by
    intro d legal
    have paid := NativeMountedMemoryExterior.turn fees f eps ⟨x,none,y⟩ move (NativeGraftMoves.place f src)
      (NativeGraftMoves.place f dst) d 0 legal (NativeMountedMemoryBlocks.native f dst)
    exact .turn (.nil _) same paid
  simpa only [List.append_nil] using (Chunks.jump before exit_)

end UndirectedSSSP.NativeMountedMemoryTransitions

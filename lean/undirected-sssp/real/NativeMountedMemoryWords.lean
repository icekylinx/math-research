import NativeMountedMemoryTransitions
import NativeMemoryRegistration
import NativeFiberSelectedPaths

/-! Bounded lifts of every selected protected semantic word on the actual
copy-refined retimed ordinary forest, across arbitrary pocket boundaries. -/
noncomputable section
namespace UndirectedSSSP.NativeMountedMemoryWords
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

local notation "marks" => NativeMarkedFiberJobs.marks (D).names
local notation "fibers" => NativeMarkedFiberJobs.table (D).count (D).names (D).fallback
local notation "addr" => NativeMarkedFiberJobs.location (D).count (D).names (D).fallback
local notation "copied" => NativeMountedMemoryDirectory.copy fees f eps
local notation "seat" => fun u : Vertex q × Fin 4 => (copied u).slot.val
local notation "basis" => NativeOldRegistration.base
local notation "live_" => NativeMarkedFiberJobs.live (D).count (D).names
local notation "shape" => fun i => (NativeMountedCopyMemory.atRoot (NativeMountedCopyMemory.pieces fees f eps) i).shape
local notation "E" => HardeningPipeline.edges q.numerical


open NativeRoles (Address)
open NativeOldRegistration (Rows)
local notation "idAt" => (NativeWideRows.entries q).get
local notation "chosen" => NativeFiberSelectedPaths.active q par
local notation "dist" => NativeCopiedBoundary.label q
local notation "wordRows" => Rows fibers ε (par).guard T chosen
local notation "R" => NativeOldRegistration.Demand (HardeningPipeline.edges q.numerical)
local notation "mesh" => NativeWideRows.mesh q 4
local notation "mac" => NativeWideRows.macroRow q
local notation "spells" => NativeNumberedLifts.Spells fibers ε (par).guard T chosen G (NativeWideWordLifts.label q)
local notation "letters" => NativeMountedMemoryLifts.Letters (fun o : R => o.row fibers ε (par).guard T) wordRows
variable (η : ℝ) (nonnegative : 0≤η)
local notation "chunks" => NativeMountedMemoryBlocks.Chunks fees f eps η dist

theorem shapes (i : Nat) : OrderedCuts.Hierarchy ((D).trees i) :=
  (NativeMountedCopyMemory.atRoot (NativeMountedCopyMemory.pieces fees f eps) i).shape

theorem letters_of {origin site : Fin (8*N)} {src dst : Address N} {rev} {word : Addresses.Word wordRows src dst}
    (spec : spells origin src rev site word) : letters src (rev.map idAt) word := by
  induction spec with
  | nil => exact .nil
  | snoc prior i e edge code selected tail ih =>
    simp only [List.map_cons,code.1]
    exact .snoc ih e _ tail

private theorem incident {x y z : Fin (8*N)} {i} (a : LocalArms.Uses G x i y) (b : LocalArms.Uses G x i z) : y=z := by
  obtain ⟨t,known,_,two⟩ := a
  obtain ⟨u,other,_,three⟩ := b
  obtain rfl := Option.some.inj (known.symm.trans other)
  rcases two with ⟨l,r⟩|⟨l,r⟩ <;> rcases three with ⟨j,k⟩|⟨j,k⟩ <;> grind

include nonnegative in
theorem scan {u v : LocalCopies.Copy (8*N)} {ids} (run : LocalWords.Lift G mesh mac u v ids)
    {src dst : Address N} {target : Fin (8*N)} {word : Addresses.Word wordRows src dst}
    (spec : spells u.site src ids.reverse target word) :
    v.site=target ∧ ∃flag,chunks flag (NativeWideBlocks.index u) (NativeWideBlocks.index v) (ids.map idAt) := by
  induction run generalizing dst target with
  | nil => cases spec;exact ⟨rfl,true,.nil _⟩
  | @row x y i before prior stored ih =>
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append] at spec
    cases spec
    rename_i physical sem previous e selected tail priorSpec edge label_
    obtain ⟨atTail,flag,work⟩ := ih priorSpec
    have incidence : LocalArms.Uses G x.site i y.site := ExecutionBridge.numbered_incidence_iff.mp
      (ExecutionBridge.actual_arc (a:=⟨x,some i,y⟩) (List.mem_append.mpr (.inl stored)))
    have atHead := incident incidence (atTail.symm ▸ edge)
    have code : NativeWideWordLifts.label q i x.site y.site e := by simpa only [atTail,atHead] using label_
    obtain ⟨o,found,left,right,demand⟩ := NativeWideDefining.numbered q x y i code.1 code.2.1 code.2.2
    have real : o∈NativeVariableCenters.occurrences q := List.mem_filterMap.mpr ⟨⟨x,some i,y⟩,List.mem_append_left _ stored,found⟩
    have law : NativeDemandWords.Selected geom dist (par).guard o.demand := demand.symm ▸ selected
    obtain ⟨next,parts⟩ := NativeMountedMemoryTransitions.numbered fees f eps η dist nonnegative o real law (left.symm ▸ work)
    refine ⟨atHead,next,?_⟩
    simpa only [List.map_append,List.map_singleton,code.1,right,demand] using parts
  | @turn x y ids prev saved ih =>
    obtain ⟨same,flag,parts⟩ := ih spec
    exact ⟨(NativeSwitchBlocks.turn mesh saved).2.2.symm.trans same,true,NativeMountedMemoryTransitions.turn fees f eps η dist x y saved parts⟩

private theorem start_zero {α : Type} {allowed : Addresses.Row α→Prop} {src dst : α}
    (w : Addresses.Word allowed src dst) {a b : Nat} (valid : Addresses.Lift a w b) : ∃j≤b,Addresses.Lift 0 w j := by
  induction w generalizing b with
  | nil => exact ⟨0,Nat.zero_le _,rfl⟩
  | snoc prev e seen join ih =>
    obtain ⟨i,first,payment⟩ := valid
    obtain ⟨j,le,start⟩ := ih first
    exact ⟨b,le_rfl,j,start,e.earlier le payment⟩

theorem bounded {src dst : Address N} (word : Addresses.Word wordRows src dst) :
    ∃i≤NativeOldRegistration.capacity fibers src dst,Addresses.Lift 0 word i := by
  obtain ⟨_,_,tr,spell⟩ := NativeWideWordLifts.reify q fibers 4 ε dist chosen (fun _ yes => yes) word
  obtain ⟨last,ids,_,_,physical,faithful⟩ := NativeWideTrace.lift q 4 (NativeCopiedBoundary.metric q) tr
  have enc := spell ids faithful
  obtain ⟨_,flag,parts⟩ := scan fees f eps 0 le_rfl physical enc
  obtain ⟨d,legal,_,route⟩ := NativeMountedMemoryBlocks.realize fees f eps 0 dist (NativeCopiedBoundary.metric q) le_rfl parts
  have reads := letters_of fees f eps enc
  rw [List.map_reverse] at reads
  obtain ⟨j,_,lift⟩ := NativeMountedMemoryRoutes.interpret fees f eps 0 chosen route reads
  obtain ⟨j,_,valid⟩ := start_zero word lift
  apply NativeDemandWords.source_cap geom dist ε (par).guard fibers (NativeGroupedSolve.positive q) (fun _ yes => yes) word
  refine ⟨min j ((fibers).last dst).val,Nat.min_le_right ..,?_⟩
  cases word with
  | nil =>
    change j=0 at valid
    simp [valid,Addresses.Lift]
  | snoc previous row mem atTail =>
    obtain ⟨e,_,rfl⟩ := mem
    obtain ⟨i,old,paid⟩ := valid
    refine ⟨i,old,?_⟩
    change OrderedCuts.PairLe _ (OrderedCuts.contracted _ ((fibers).old e.head (min j ((fibers).last e.head).val)))
    simpa only [NativeOldRegistration.Demand.row,OrderedCuts.forestRow,NativeOldRegistration.Fibers.old,
      NativeOldRegistration.Fibers.slot,Nat.min_assoc,Nat.min_self] using paid

end UndirectedSSSP.NativeMountedMemoryWords

import NativeAtomCopyRuns

/-! Install long original occurrences beside the retained radial short rows.
A reset goes from a legal donor copy to the recipient's native inward
copy. The original cap comparison is evaluated once per occurrence. -/
noncomputable section
namespace UndirectedSSSP.NativeAtomResetProgram
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeAtomBank (Entry)
open NativeVariableCenters (Prepared)
open NativeShadowSeeds (seed back)
open NativeCopiedRows (Placement)
open NativeAtomCopyDispatch (Move slot)
set_option quotPrecheck false
set_option maxHeartbeats 600000
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s} {q : mask.Quotient}
  {limit : Nat} {p : Prepared q (seed q limit) (back q limit)} {index : NativeAtomCapIndex.Compiled q limit}
  {ε : ℝ≥0} (e : Entry q limit p index ε)
local notation "par" => NativeRadialCompiler.parameters q.addresses.size
local notation "geo" => NativeGroupedSolve.geometry q par
local notation "cache" => e.out.base.cache
local notation "part" => NativeAtomServiceGraph.block cache
local notation "inlet" => NativeAtomServiceGraph.entrance cache
local notation "graph" => NativeAtomServiceGraph.localGraph cache (ε/65)
local notation "conn" => NativeAtomServiceGraph.connected cache (ε/65)
local notation "start" => inlet e.out.piece.atom.anchor
local notation "stage" => (NativeAtomOrdinaryWord.scale q).rank
local notation "H" => NativeSubatomZeroNames.Cell graph conn start stage
local notation "donor" => NativeSubatomBusinessRows.handle graph conn start stage
local notation "grid" => NativeSubatomProgram.grid graph conn start stage
local notation "edges" => HardeningPipeline.edges q.numerical
local notation "Op" => NativeLocalCenters.Occurrence geo (NativeWideDefining.role q ∘ e.out.piece.block.names.get) (par).guard
local notation "outer" => (fun i => NativeWideBlocks.decode (e.out.piece.block.names.get i))

def move (op : Op) (a : LocalCopies.Copy (part).size) : Move edges H :=
  let target := LocalCopies.native (inlet op.toPort) .inward
  ⟨donor a,donor target,slot (outer op.fromPort) a,slot (outer op.toPort) target,op.demand⟩

def issue (op : Op) : List (Move edges H) :=
  if (ε/5)*NativeDemandWords.support geo ε (par).guard op.demand<e.out.value then [] else
    ((LocalCopies.copies (inlet op.fromPort)).filter (fun a => decide (LocalCopies.legal grid a))).map (move e op)

def rows := e.out.piece.atom.rows.flatMap (issue e)

theorem listed (op : Op) (saved : op∈e.out.piece.atom.rows) (long : op∉(cache).short)
    (a : LocalCopies.Copy (part).size) (from_ : a.site=inlet op.fromPort) (legal : LocalCopies.legal grid a) :
    move e op a∈rows e := by
  have excluded : op∉e.out.piece.atom.shortRows ε e.out.value := (cache).short_exact ▸ long
  have large : ¬(ε/5)*NativeDemandWords.support geo ε (par).guard op.demand<e.out.value :=
    fun small => excluded ((NativeCenterWords.short_exact ..).mpr ⟨saved,small⟩)
  apply List.mem_flatMap.mpr
  refine ⟨op,saved,?_⟩
  simp only [issue,ite_eq_right large]
  exact List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨(LocalCopies.copies_mem _ _).mpr from_,decide_eq_true legal⟩,rfl⟩

theorem count : (rows e).length≤4*e.out.piece.atom.rows.length := by
  have each (op : Op) : (issue e op).length≤4 := by
    unfold issue
    split
    · exact Nat.zero_le _
    · rw [List.length_map]
      exact List.length_filter_le ..
  change (List.flatMap (issue e) _).length≤_
  generalize e.out.piece.atom.rows=xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    have one := each x
    omega

def directory := BusinessIndex.bucketed (fun a : Move edges H => some a.tail)
  (NativeAtomCopyDispatch.build e stage ++ rows e)

theorem registered (op : Op) (saved : op∈e.out.piece.atom.rows) (long : op∉(cache).short)
    (a : LocalCopies.Copy (part).size) (from_ : a.site=inlet op.fromPort) (legal : LocalCopies.legal grid a) :
    move e op a∈(directory e).get (donor a) := by
  rw [directory,BusinessIndex.bucketed_at]
  exact List.mem_filter.mpr ⟨List.mem_append_right _ (listed e op saved long a from_ legal),by simp [move]⟩

def program (layout : Placement q.addresses.size 16) :=
  NativeAtomCopyRuns.code (NativeRoles.table geo) layout (NativeAtomCopyDispatch.build e stage ++ rows e)

end UndirectedSSSP.NativeAtomResetProgram

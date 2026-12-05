import NativeLargeBaseArchive
import NativeLargeMailbox

/-! Base leaves are actual shell-copy names. A directed internal row keeps
its local ordinal, each exterior row is stored once at its real tail,
and its output keeps the physical original walk and numbered shell head. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeBasePorts
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeLargePivots (Stage)
open NativeLargeSubatoms (Node state)
open NativeLargeSubatomGraph (block graph)
open NativeLargeExteriorReceipts (Deposit)
open NativeWideBlocks (index price)
open NativeClockGaps (Route)
open NativeOrdinaryService (Receipt)
open LocalCopies (Arc)
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)
variable (out : NativeSmallBranchInput.Result (NativeAuxiliaryForest.input p pos))
variable {r : Fin (4*n)} {t : Node n m} (found : (state p pos out).trees.get r=some t)
set_option quotPrecheck false
set_option maxHeartbeats 850000
local notation "part" => block p pos out found
local notation "edges" => graph p pos out found
local notation "raw" => NativeLargeInternalRows.rows p pos out r
local notation "G" => OriginalSSSP.Graph es
local notation "site" => NativeLargeServiceLedger.originalSite p pos out found
local notation "Q" => Fin (part).size
local notation "cross" => NativeLargeExteriorRows.crossings p pos out r
local notation "boss" => NativeLargeInternalRows.owner p pos out

def wires :=
  let source := edges
  Vector.ofFn (fun i : Fin (raw).length =>
    (⟨(source.get i).left,(source.get i).right,some i,(source.get i).weight⟩ :
      NativeSubatomBusinessRows.Wire Q (raw).length))

theorem read (i : Fin (raw).length) : (wires p pos out found).get i=
    ⟨((edges).get i).left,((edges).get i).right,some i,((edges).get i).weight⟩ := Vector.getElem_ofFn i.isLt

def road (i : Fin (raw).length) :
    Route G (site ((wires p pos out found).get i).tail) (site ((wires p pos out found).get i).head)
      ((wires p pos out found).get i).weight := by
  rw [read]
  exact NativeLargeServiceLedger.project p pos out found (.edge i _ ⟨_,rfl,rfl,.inl ⟨rfl,rfl⟩⟩)

def address (a : Arc n m) := (part).index (index a.tail)

def table := BusinessIndex.bucketed (fun a => some (address p pos out found a)) cross

theorem listed (x : Q) (a : Arc n m) : a∈(table p pos out found).get x ↔
    a∈NativeLargeGateGeometry.bank p pos out ∧ boss (index a.tail)=r ∧ boss (index a.head)≠r ∧
    address p pos out found a=x := by
  rw [table,BusinessIndex.bucketed_at,List.mem_filter,decide_eq_true_eq,NativeLargeExteriorRows.routed]
  simp only [Option.some.injEq,and_assoc]

def receive (d : Deposit es s) (atRoot : boss (index d.head)=r) (floor : ℝ) : Receipt G s site :=
  ⟨⟨(part).index (index d.head),d.cost,floor⟩,
    (NativeLargeExteriorReceipts.site p pos out found d.head atRoot).symm ▸ d.walk⟩

def emit (x : Q) (fare : ℝ≥0) (paid : OriginalOutput.OriginalWalk G s (site x) fare)
    (a : Arc n m) (hit : a∈(table p pos out found).get x) : Deposit es s := by
  obtain ⟨physical,tail,_,same⟩ := (listed p pos out found x a).mp hit
  have origin : site x=a.tail.site := same ▸ NativeLargeExteriorReceipts.site p pos out found a.tail tail
  have left := origin ▸ paid
  refine ⟨a.head,a.id,fare+price es a,?_⟩
  rcases NativeLargeGateGeometry.physical p pos out a physical with ⟨empty,at_⟩|⟨i,id_,edge,_⟩
  · simpa [NativeWideBlocks.price,empty,←at_] using left
  · simpa [NativeWideBlocks.price,id_] using (OriginalOutput.Walk.snoc left edge trivial)

def outgoing (x : Q) (fare : ℝ≥0) (paid : OriginalOutput.OriginalWalk G s (site x) fare) :=
  ((table p pos out found).get x).attach.map (fun a => emit p pos out found x fare paid a.val a.property)

theorem volume (x : Q) (fare : ℝ≥0) (paid : OriginalOutput.OriginalWalk G s (site x) fare) :
    (outgoing p pos out found x fare paid).length=((table p pos out found).get x).length := by
  simp [outgoing]

end UndirectedSSSP.NativeLargeBasePorts

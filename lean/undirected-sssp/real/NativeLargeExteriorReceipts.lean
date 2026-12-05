import NativeLargeExteriorRows

/-! At a nested service boundary, extend the actual global walk through the shell dart and deliver it to the native inward handle of the receiving subatom. Numberless turns preserve its price. -/
noncomputable section
namespace UndirectedSSSP.NativeLargeExteriorReceipts
open scoped NNReal
open OriginalSSSP (Edges)
open OriginalOutput (OriginalWalk)
open TruncatedPrim (Connected)
open NativeLargePivots (Stage)
open NativeLargeSubatoms (Node state directory)
open NativeLargeSubatomGraph (graph block connected)
open NativeLargeGateGeometry (bank)
open NativeLargeInternalRows (owner)
open NativeWideBlocks (index price)
open LocalCopies (Arc Copy)
open NativeOrdinaryService (Receipt)
set_option quotPrecheck false
set_option maxHeartbeats 800000
variable {n m j : Nat} {es : Edges n m} {conn : Connected (OriginalLocal.tagged es)} {s : Fin n}
variable (p : Stage es conn s j) (pos : ∀i,0<(es.get i).weight)
variable (out : NativeSmallBranchInput.Result (NativeAuxiliaryForest.input p pos))
local notation "G" => OriginalSSSP.Graph es
local notation "boss" => owner p pos out

structure Deposit (es : Edges n m) (s : Fin n) where
  head : Copy n
  via : Option (Fin m)
  cost : ℝ≥0
  walk : OriginalWalk (OriginalSSSP.Graph es) s head.site cost

variable {r : Fin (4*n)} {t : Node n m} (stored : (state p pos out).trees.get r=some t)
local notation "part" => block p pos out stored
local notation "edges" => graph p pos out stored
local notation "con" => connected p pos out stored
local notation "start" => (⟨0,(part).positive⟩ : Fin (part).size)
local notation "K" => NativeLargeServiceLedger.Handles p pos out stored
local notation "pts" => NativeSubatomPositiveRoutes.anchors edges con start j
local notation "home" => NativeLargeServiceLedger.originalSite p pos out stored
local notation "point" => home ∘ (pts).site
local notation "handle" => NativeSubatomBusinessRows.handle edges con start j
local notation "table" => NativeLargeExteriorRows.table p pos out stored

theorem site (x : Copy n) (owned : boss (index x)=r) : home ((part).index (index x))=x.site := by
  have in_ := (NativeLargeInternalRows.owns_iff p pos out stored _).mp owned
  have names := NativeAtomBlock.exact (directory p pos out) (NativeLargeSubatoms.valid p pos out) r t stored
  have same := (part).lookup (index x) (names.symm ▸ in_)
  simp only [NativeLargeServiceLedger.originalSite,same,NativeWideBlocks.decode_index]

def receive (z : Deposit es s) (owned : boss (index z.head)=r) (floor : ℝ) : Receipt G s point := by
  let cp := LocalCopies.native ((part).index (index z.head)) .inward
  let route := NativeLargeServiceLedger.project p pos out stored (NativeSubatomBusinessRows.approach edges con start j cp)
  have zero := route.back.walk
  change OriginalWalk G (home ((part).index (index z.head))) (point (handle cp)) 0 at zero
  rw [site p pos out stored z.head owned] at zero
  exact ⟨⟨handle cp,z.cost,floor⟩,by simpa only [add_zero] using z.walk.append zero⟩

theorem native (z : Deposit es s) (owned : boss (index z.head)=r) (floor : ℝ) :
    (receive p pos out stored z owned floor).target=handle (LocalCopies.native ((part).index (index z.head)) .inward) ∧
      (receive p pos out stored z owned floor).price=z.cost := ⟨rfl,rfl⟩

def emit (tag : K) (d : ℝ≥0) (attained : OriginalWalk G s (point tag) d)
    (row : Copy (part).size × Arc n m) (kept : row∈(table).get tag) : Deposit es s := by
  refine ⟨row.2.head,row.2.id,d+price es row.2,?_⟩
  obtain ⟨physical,tail,_,local_,name⟩ := (NativeLargeExteriorRows.listed p pos out stored tag row.1 row.2).mp kept
  let approach := NativeLargeServiceLedger.project p pos out stored (NativeSubatomBusinessRows.approach edges con start j row.1)
  have leg := approach.walk
  change OriginalWalk G (point (handle row.1)) (home row.1.site) 0 at leg
  rw [name,local_,site p pos out stored row.2.tail tail] at leg
  have left : OriginalWalk G s row.2.tail.site d := by simpa only [add_zero] using attained.append leg
  rcases NativeLargeGateGeometry.physical p pos out row.2 physical with ⟨empty,same⟩|⟨k,numbered,hop,_⟩
  · simpa [NativeWideBlocks.price,empty,←same] using left
  · simpa [NativeWideBlocks.price,numbered] using (OriginalOutput.Walk.snoc left hop trivial)

def outgoing : (tag : K) → (d : ℝ≥0) → OriginalWalk G s (point tag) d → List (Deposit es s) :=
  let exits := table
  fun tag d attained => (exits.get tag).attach.map (fun row => emit p pos out stored tag d attained row.val row.property)

theorem paid (tag : K) (d : ℝ≥0) (attained : OriginalWalk G s (point tag) d) :
    (outgoing p pos out stored tag d attained).length=((table).get tag).length := by simp [outgoing]

theorem dispatched (a : Arc n m) (physical : a∈bank p pos out) (from_ : boss (index a.tail)=r)
    (exterior : boss (index a.head)≠r) (c : Copy (part).size) (placed : c.site=(part).index (index a.tail))
    (d : ℝ≥0) (attained : OriginalWalk G s (point (handle c)) d) :
    ∃z∈outgoing p pos out stored (handle c) d attained,z.head=a.head ∧ z.via=a.id ∧ z.cost=d+price es a := by
  have kept := (NativeLargeExteriorRows.listed p pos out stored (handle c) c a).mpr ⟨physical,from_,exterior,placed,rfl⟩
  let row : {z // z∈(table).get (handle c)} := ⟨(c,a),kept⟩
  exact ⟨_,List.mem_map_of_mem (List.mem_attach _ row),rfl,rfl,rfl⟩

end UndirectedSSSP.NativeLargeExteriorReceipts

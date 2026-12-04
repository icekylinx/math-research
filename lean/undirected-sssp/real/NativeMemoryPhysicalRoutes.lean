import NativeCappedMemory
import NativePlanningRoutes

/-! A shared physical MST distance cache for actual memory handles. Each
quote uses one LCA and three root-length reads. The witness follows real
original edge IDs and includes the exact offset change of the roles. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
namespace UndirectedSSSP.NativeMemoryPhysicalRoutes
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open OriginalSSSP (Edges)
open NativeClockGaps (Leg Route)
open PathBound (Weighted)
variable {n m : Nat}

theorem numbered (es : Edges n m) {x y : Fin n} {w : ℝ} (path : Weighted (LocalArms.physical es) x y w) :
    ∃d : ℝ≥0,(d:ℝ)=w ∧ Nonempty (Route (OriginalSSSP.Graph es) x y d) := by
  induction path with
  | nil x => exact ⟨0,rfl,⟨.point x⟩⟩
  | @cons x y z w s first rest ih =>
    obtain ⟨i,edge,price⟩ := first
    obtain ⟨d,read,⟨route⟩⟩ := ih
    exact ⟨(es.get i).weight+d,by rw [NNReal.coe_add,read];exact congrArg (·+s) price,
      ⟨.join (.edge i _ edge) route⟩⟩

variable {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : NativeGroupedSolve.Parameters) (D : NativeMemoryJobs.Forest q.addresses.size)
local notation "E" => HardeningPipeline.edges q.numerical
local notation "root" => (NativeGroupedSolve.prepared q p).tree
local notation "pts" => NativeCappedMemory.anchors q p D
local notation "H" => NativeMemoryJobs.Handle q D

theorem valid : MSTTreeBuilder.Good (OriginalLocal.tagged E) (NativeGroupedSolve.prepared q p).ids (root).tree := by
  have eq : NativeGrid.record E=q.numerical := by
    funext i
    simp only [NativeGrid.record,HardeningPipeline.edges_get]
  rw [OriginalLocal.tagged,eq]
  exact (root).valid

def horizontal : Fin q.addresses.size→Fin q.addresses.size→ℝ≥0 :=
  let index := IndexedLCA.build (root).tree
  let distances := NativePlanningDepths.table E (root).tree
  fun x y =>
    let ancestor := IndexedLCA.query (root).tree index x y
    let pivot := distances.get ancestor
    distances.get x+distances.get y-(pivot+pivot)

theorem realized (x y : Fin q.addresses.size) :
    Nonempty (Route (OriginalRows.graph E) x y (horizontal q p x y)) := by
  have all (v : Fin q.addresses.size) : v∈(root).tree.sites := (root).allSites ▸ Finset.mem_univ v
  obtain ⟨d,formula,path⟩ := NativePlanningRoutes.detour E (valid q p) x y (all x) (all y)
  let pivot := IndexedLCA.query (root).tree (IndexedLCA.build (root).tree) x y
  have same : horizontal q p x y=d := by
    change (NativePlanningDepths.table E (root).tree).get x+
      (NativePlanningDepths.table E (root).tree).get y-
      ((NativePlanningDepths.table E (root).tree).get pivot+
       (NativePlanningDepths.table E (root).tree).get pivot)=d
    rw [NativePlanningDepths.read E (EulerAncestors.from_graph (valid q p)) (all x),
      NativePlanningDepths.read E (EulerAncestors.from_graph (valid q p)) (all y),
      NativePlanningDepths.read E (EulerAncestors.from_graph (valid q p)) (all pivot),←formula,add_tsub_cancel_left]
  obtain ⟨e,cost,route⟩ := numbered E (NativePlanningRoutes.original E path)
  have eq : e=d := by exact_mod_cast cost
  subst e
  exact same.symm ▸ route

def vertical (a b : H) : ℝ≥0 := ⟨|(pts).offset b-(pts).offset a|,abs_nonneg _⟩

def roads : (a b : H)→Leg (OriginalRows.graph E) pts a b :=
  let lengths := horizontal q p
  fun a b =>
    ⟨lengths ((pts).site a) ((pts).site b),Classical.choice (realized q p _ _),vertical q p D a b,le_rfl⟩

theorem priced (a b : H) :
    (roads q p D a b).cost=(horizontal q p ((pts).site a) ((pts).site b):ℝ)+|(pts).offset b-(pts).offset a| := rfl

end UndirectedSSSP.NativeMemoryPhysicalRoutes

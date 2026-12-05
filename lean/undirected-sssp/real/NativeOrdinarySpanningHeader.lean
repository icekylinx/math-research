import NativeOrdinaryHeaderMetric

/-! The exterior end bucket only needs a light spanning subgraph. Its
physical bridges are the original numbered edges satisfying the strict
cutoff and the zero links to native entrances. Heavy input rows remain in
the independently compiled ordinary business graph. -/
noncomputable section
namespace UndirectedSSSP.NativeOrdinarySpanningHeader
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeMergeHierarchy (Tree Link Arc)
open NativeClockGaps (Route)
open NativeSubatomExteriorBridges (entrance attach original bridges)
open NativeSubatomZeroNames (Cell)
open Bottleneck (Path)
variable {n m : Nat} (es : Edges n m) (q : ℝ≥0)

def Spans := ∀x y,Path (fun x y => ∃i,LocalArms.Uses es x i y ∧ (es.get i).weight<2*q) x y

variable (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
set_option maxHeartbeats 1700000
local notation "K" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph es conn s j) (NativeSubatomZeroNames.zero es conn s j)).1
local notation "pts" => NativeSubatomPositiveRoutes.anchors es conn s j
local notation "topfee" => NativeSubatomExteriorBridges.fee es conn s j
local notation "ep" => entrance es conn s j

def top := (bridges es conn s j ()).filter (fun e => decide (topfee e.id<2*q))
local notation "high" => top es q conn s j

theorem selected (e : Link K (Fin m⊕Fin K) Unit) :
    e∈high ↔ e∈bridges es conn s j () ∧ topfee e.id<2*q := by simp [top]

theorem connected (qp : 0<q) (span : Spans es q) (x y : Cell es conn s j) :
    Path (Arc high (fun _ => True)) x y := by
  have attached (a : Fin K) : Arc high (fun _ => True) a (ep ((pts).site a)) := by
    refine ⟨attach es conn s j () a,(selected es q conn s j _).mpr ⟨?_,mul_pos (by norm_num) qp⟩,trivial,.inl ⟨rfl,rfl⟩⟩
    exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange a))
  have physical {u v : Fin n} (i : Fin m) (inc : LocalArms.Uses es u i v) (small : (es.get i).weight<2*q) :
      Arc high (fun _ => True) (ep u) (ep v) := by
    obtain ⟨e,found,_,ends⟩ := inc
    obtain rfl := Option.some.inj found
    refine ⟨original es conn s j () i,(selected es q conn s j _).mpr ⟨?_,small⟩,trivial,?_⟩
    · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i))
    · rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr ⟨rfl,rfl⟩
  have middle {u v} (p : Path (fun x y => ∃i,LocalArms.Uses es x i y ∧ (es.get i).weight<2*q) u v) :
      Path (Arc high (fun _ => True)) (ep u) (ep v) := by
    induction p with
    | nil => exact .nil _
    | cons edge _ ih =>
      obtain ⟨i,inc,small⟩ := edge
      exact .cons (physical i inc small) ih
  exact .cons (attached x) ((middle (span ((pts).site x) ((pts).site y))).append (.cons (attached y).symm (.nil _)))

variable (C : Nat) (pos : 0<C)
local notation "U" => NativeSubatomClockRouting.unit es conn s j C pos
local notation "E" => NativeSubatomClockRouting.rows es conn s j C pos
local notation "B" => (NativeSubatomEventOrder.schedule es conn s j).length
local notation "S" => Fin B⊕(Fin m⊕Fin K)
local notation "fee" => NativeSubatomScaleSource.fee es conn s j
local notation "price" => NativeOrdinaryHeaderSource.grade fee topfee
local notation "wires" => NativeSubatomBusinessRows.wires es conn s j
local notation "net" => NativeOrdinaryWriters.graph (OriginalSSSP.Graph es) (pts).site wires

def source := NativeOrdinaryHeaderSource.rows U q E high
local notation "src" => source es q conn s j C pos
local notation "st" => NativeIntegerRouting.state src
local notation "feeOf" => fun e : Link K S Nat => price e.id

theorem physical (qp : 0<q) (e : Link K S (Fin (B+1))) (used : e∈src) :
    Nonempty (Route (OriginalSSSP.Graph es) ((pts).site e.tail) ((pts).site e.head) (price e.id)) ∧
      0<NativeOrdinaryHeaderSource.width U q e.height ∧ NativeOrdinaryHeaderSource.width U q e.height≤q ∧
      price e.id<4*NativeOrdinaryHeaderSource.width U q e.height := by
  apply NativeOrdinaryHeaderSource.priced U q E high (OriginalSSSP.Graph es) pts fee topfee qp _ _ e used
  · intro l member
    obtain ⟨walk,positive,paid⟩ := NativeSubatomClockPhysical.source es conn s j C pos l member
    exact ⟨walk,positive,by exact_mod_cast paid⟩
  · intro l member
    obtain ⟨old,small⟩ := (selected es q conn s j l).mp member
    exact ⟨NativeSubatomExteriorBridges.leg es conn s j () l old,small⟩

theorem roadsAt (qp : 0<q) (r : Fin K) (t : Tree K S Nat) (read : (st).trees.get r=some t)
    (e : Link K S Nat) (used : e∈t.links) :
    Nonempty (Route net ((pts).site e.tail) ((pts).site e.head) (price e.id)) := by
  let lv := NativeBucketQueries.levels (B+1)
  have listed : e∈NativeIntegerMerge.ordered lv src := NativeMergeHierarchy.forest_link
    (NativeIntegerMerge.sorted _ _ NativeIntegerRouting.ascending) ((NativeMergeHierarchy.mem_forest _ _).mpr ⟨r,read⟩) used
  obtain ⟨a,member,rfl⟩ := (NativeIntegerMerge.ordered_mem _ _ _).mp listed
  obtain ⟨walk⟩ := (physical es q conn s j C pos qp a member).1
  exact ⟨NativeOrdinaryWriters.lift (OriginalSSSP.Graph es) (pts).site wires walk⟩

def quote := NativeCertificateMetricCache.query st (NativeIntegerRouting.good src) feeOf

def roads (qp : 0<q) (span : Spans es q) :=
  NativeOrdinaryMetricRoads.roads net st (NativeIntegerRouting.good src) feeOf (pts).site
    (roadsAt es q conn s j C pos qp) (NativeOrdinaryHeaderSource.connected U q E high (connected es q conn s j qp span))
    pts (fun _ => rfl) (fun _ => rfl)

theorem charged (qp : 0<q) (span : Spans es q) (a b : Fin K) :
    (roads es q conn s j C pos qp span a b).cost=(quote es q conn s j C pos a b:ℝ) := by
  change (_:ℝ)+(0:ℝ)=_
  exact add_zero _

end UndirectedSSSP.NativeOrdinarySpanningHeader

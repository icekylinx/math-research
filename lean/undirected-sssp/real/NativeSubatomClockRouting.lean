import NativeSubatomClockPalette
import NativeSubatomSparseQueries

/-! Route the planning occurrences once at the actual selected clock
units. Equal-unit regions inherit their top input ordinal; a single
direct-address table suffices for the units of all independent roots.
The external boundary is kept separate from every finite source ID. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomClockRouting
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeMergeHierarchy (Tree Link)
open NativeSubatomOrdinalBands (record)
open NativeSubatomPhysicalForest (Slot)
open NativeScaleRoots (Metric)
open NativeScaleDivergence (Aligned)
open NativeLocalGatePass (Price)
variable {n m : Nat} {I : Type*}

theorem image {t : Tree n I Metric} {u : Tree n I ℝ} (same : Aligned t u) (e : Link n I Metric) (mem : e∈t.links) :
    ∃a∈u.links,a.tail=e.tail ∧ a.head=e.head ∧ a.id=e.id ∧ a.height≤e.height.height ∧ e.height.height<2*a.height := by
  induction same with
  | leaf => contradiction
  | join f unit lo hi _ _ il ir =>
    rcases List.mem_cons.mp mem with rfl|sub
    · exact ⟨_,List.mem_cons_self,rfl,rfl,rfl,lo,hi⟩
    · rcases List.mem_append.mp sub with left|right
      · obtain ⟨e,seen,rest⟩ := il left
        exact ⟨e,List.mem_cons_of_mem _ (List.mem_append_left _ seen),rest⟩
      · obtain ⟨e,seen,rest⟩ := ir right
        exact ⟨e,List.mem_cons_of_mem _ (List.mem_append_right _ seen),rest⟩

variable (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j C : Nat) (positive : 0<C)
set_option quotPrecheck false
local notation "F" => NativeSubatomPositiveCertificate.forest es conn s j
local notation "B" => (NativeSubatomEventOrder.schedule es conn s j).length
local notation "k" => (NativeBareComponents.partition (NativeSubatomZeroNames.graph es conn s j) (NativeSubatomZeroNames.zero es conn s j)).1
local notation "T" => Tree k (Slot es conn s j) Metric
local notation "bank" => NativeSubatomSparseInput.planning es conn s j
local notation "location" => NativeSubatomSparseInput.place es conn s j
local notation "table" => NativeSubatomClockPalette.palette es conn s j C positive
local notation "lv" => NativeSubatomScaleSource.level es conn s j C positive
local notation "S" => Slot es conn s j

def unit (i : S) : ℝ≥0 := ((table).get i).getD 0
local notation "U" => unit es conn s j C positive

def forest : List (Tree k S (Fin B)) :=
  let values := table
  (F).map (record (fun i => (values.get i).getD 0) none)
local notation "ts" => forest es conn s j C positive

def rows := (ts).flatMap Tree.links
local notation "E" => rows es conn s j C positive

def price (i : Fin (B+1)) : Price := if low : i.val<B then (U ⟨i.val,low⟩:Price) else ⊤
local notation "H" => price es conn s j C positive

def graph :=
  let values := table
  let fee i := ((values.get i).getD 0:ℝ≥0)
  let levels := fun i : Fin (B+1) => if low : i.val<B then (fee ⟨i.val,low⟩:Price) else ⊤
  let bridges := ((F).map (record fee none)).flatMap Tree.links
  NativeSparseGroupGraph.graph bridges location levels bank

theorem actual : graph es conn s j C positive=NativeSparseGroupGraph.graph E location H bank := rfl

theorem finite (i : Fin B) : H i.castSucc=(U i:Price) := by
  unfold price
  rw [dite_eq_left (show i.castSucc.val<B from i.isLt)]
  rfl

theorem external : H (Fin.last B)=⊤ := by simp [price]

theorem read (t : T) (mem : t∈F) (e : Link _ _ ℝ) (inside : e∈(lv t).links) : (U e.id:ℝ)=e.height := by
  have stored : lv t∈NativeSubatomClockPalette.forest es conn s j C positive := List.mem_map.mpr ⟨t,mem,rfl⟩
  have positive_ := (NativeSubatomClockPalette.addresses es conn s j C positive _ stored e inside).2.2
  rw [unit,NativeSubatomClockPalette.read es conn s j C positive _ stored e inside,Option.getD_some,Real.coe_toNNReal _ positive_.le]

theorem calibrated (t : T) (mem : t∈F) (e : Link _ _ Metric) (used : e∈t.links) :
    0<U e.id ∧ (U e.id:ℝ)≤e.height.height ∧ e.height.height<2*(U e.id:ℝ) := by
  obtain ⟨a,seen,_,_,id,lower,upper⟩ := image (NativeSubatomScaleSource.aligned es conn s j C positive t mem) e used
  have quote := read es conn s j C positive t mem a seen
  rw [id] at quote
  have pos : 0<(U e.id:ℝ) := by linarith [e.height.positive]
  exact ⟨by exact_mod_cast pos,quote.trans_le lower,upper.trans_eq (by rw [quote])⟩

theorem ordered (t : Tree k S (Fin B)) (mem : t∈ts) : t.Ordered := by
  obtain ⟨u,inside,rfl⟩ := List.mem_map.mp mem
  exact NativeSubatomOrdinalBands.ordered U none u (NativeSubatomSparseInput.origins es conn s j u inside) (by simp)

theorem joined (t : Tree k S (Fin B)) (mem : t∈ts) : t.Joined := by
  obtain ⟨u,inside,rfl⟩ := List.mem_map.mp mem
  exact NativeSubatomOrdinalBands.joined U none u (NativeSubatomPositiveCertificate.joined es conn s j _ inside)

theorem partition : ((ts).flatMap Tree.leaves).Perm (List.finRange k) := by
  simpa only [forest,List.flatMap_map,Function.comp_def,NativeSubatomOrdinalBands.leaves] using NativeSubatomPositiveCertificate.partition es conn s j

theorem count : (graph es conn s j C positive).length≤8*m+4*n := by
  rw [actual]
  exact (NativeSparseGroupGraph.count E location H bank).trans (NativeSubatomProgram.row_count es conn s j)

end UndirectedSSSP.NativeSubatomClockRouting

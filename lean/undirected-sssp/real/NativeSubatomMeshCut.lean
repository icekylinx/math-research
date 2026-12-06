import NativeSubatomBandGrid

/-! Pick the physical cutoff of every ordinary block. The dyadic
predecessor is read from the materialized shared window in aligned
blocks. Independent blocks start their mesh at the attained radius,
including the literal zero case. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomMeshCut
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomBlockRadii (Block base)
open NativeSubatomBlockWindows (Mode maxima)
open NativeSubatomBandQueries (queries interval)
open NativeSubatomBandGrid (grid)
open ReferenceGateWindows (GlobalPred Location)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "B" => Block es conn s j
local notation "minR" => base es conn s j
local notation "maxE" => maxima es conn s j
local notation "table" => grid es conn s j
local notation "modes" => NativeSubatomBlockWindows.modes es conn s j

def locate {k : Nat} (g : ReferenceGateWindows.Windows k) (i : Fin k) (z : ℝ≥0) :=
  ReferenceGateWindows.registered g (toLex (z,i.val))

def cuts :=
  let tags := NativeSubatomBlockWork.evaluate es conn s j
  let base_ := minR
  let g := table
  Vector.ofFn fun c : B =>
    let z := base_.get c
    match (tags.get c).1 with
    | .aligned i => ((locate g i z).map fun (r : Location) => g.value r.index).getD z
    | _ => z

theorem registered (c : B) (i : NativeSubatomCorridorNames.Slot es conn s) (at_ : (modes).get c=.aligned i) :
    (⟨i,(minR).get c,max ((minR).get c) ((maxE).get c)⟩ : NativeGateRangeAssembly.Query _)∈queries es conn s j := by
  apply List.mem_append_left
  apply List.mem_append_right
  apply List.mem_filterMap.mpr
  refine ⟨c,List.mem_finRange _,?_⟩
  rw [(NativeSubatomBlockWork.read es conn s j c).1,at_]
  rfl

theorem aligned (c : B) (i : NativeSubatomCorridorNames.Slot es conn s) (at_ : (modes).get c=.aligned i) :
    ∃ r,locate table i ((minR).get c)=some r ∧ (cuts es conn s j).get c= (table).value r.index ∧
       GlobalPred table r.index ((minR).get c) ∧ (minR).get c<2*(cuts es conn s j).get c := by
  obtain ⟨_,r,_,read,pred,half,_,_⟩ := NativeSubatomBandGrid.locate es conn s j _ (registered es conn s j c i at_)
    _ le_rfl (le_max_left ..)
  change locate table i ((minR).get c)=some r at read
  have val_ : (cuts es conn s j).get c= (table).value r.index := by
    rw [cuts,show (Vector.ofFn _).get c=_ from Vector.getElem_ofFn c.isLt,(NativeSubatomBlockWork.read es conn s j c).1,at_]
    simp only [read,Option.map_some,Option.getD_some]
  exact ⟨r,read,val_,pred,val_.symm ▸ half⟩

theorem independent (c : B) (at_ : (modes).get c=.zero ∨ (modes).get c=.isolated) :
    (cuts es conn s j).get c=(minR).get c := by
  rw [cuts,show (Vector.ofFn _).get c=_ from Vector.getElem_ofFn c.isLt,(NativeSubatomBlockWork.read es conn s j c).1]
  rcases at_ with h|h <;> rw [h]

theorem range (c : B) : (cuts es conn s j).get c≤(minR).get c ∧ (minR).get c≤2*(cuts es conn s j).get c := by
  cases tag : (modes).get c with
  | zero => rw [independent es conn s j c (.inl tag)];exact ⟨le_rfl,by simp [two_mul]⟩
  | isolated => rw [independent es conn s j c (.inr tag)];exact ⟨le_rfl,by simp [two_mul]⟩
  | aligned i =>
    obtain ⟨_,_,eq,pred,half⟩ := aligned es conn s j c i tag
    exact ⟨eq.symm ▸ pred.2.1,half.le⟩

end UndirectedSSSP.NativeSubatomMeshCut

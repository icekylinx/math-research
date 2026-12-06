import NativeSubatomLocalGrid
import NativeSubatomTinySort

/-! Classify each retained internal edge by one short table lookup.
Rows below their block's cutoff have their exact physical weight.
An aligned edge between the predecessor cutoff and the block minimum
inherits that very predecessor, even when its price lies below the
registered interval. Positive coarse classes enclose their source
prices in [a,2a). -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomRoundedInner
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeSubatomBlockRadii (Block base owner)
open NativeSubatomBlockWindows (Mode maxima)
open NativeSubatomTreeRows (Ord)
open NativeSubatomGateRows (edges)
open NativeSubatomMeshCut (cuts locate)
open ReferenceGateWindows (Location)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "B" => Block es conn s j
local notation "shared" => NativeSubatomBandGrid.grid es conn s j
local notation "private_" => NativeSubatomLocalGrid.grids es conn s j
local notation "G" => NativeSubatomTinyParts.graph es conn s j
local notation "minR" => base es conn s j
local notation "maxE" => maxima es conn s j
local notation "fees" => cuts es conn s j
local notation "modes" => NativeSubatomBlockWindows.modes es conn s j

inductive Code (blocks : Type*) where
  | zero | exact | localBand (block : blocks) (index : Nat) | globalBand (index : Nat)
  deriving DecidableEq

def encode {k : Nat} {C : Type*} (globalGrid : ReferenceGateWindows.Windows k) (localGrid : ReferenceGateWindows.Windows 1)
    (c : C) (mode : Mode k) (t z w : ℝ≥0) : Code C × Nat :=
  if w<t then (.exact,1) else
    match mode with
    | .zero => (.zero,1)
    | .isolated => (locate localGrid 0 w).elim (.zero,1) (fun r => (.localBand c r.index,1+r.comparisons))
    | .aligned i =>
      let ask := max z w
      (locate globalGrid i ask).elim (.zero,2) (fun r => (.globalBand r.index,2+r.comparisons))

def run :=
  let big := shared
  let locals := private_
  let tags := NativeSubatomBlockWork.evaluate es conn s j
  let cut := fees
  let rad := minR
  let homes := (NativeBareComponents.partition (edges es conn s j) (NativeGateBlockSweep.flags (edges es conn s j) (NativeSubatomGateRows.ranks es conn s j))).2.owner
  (G).map fun e =>
    let c := homes.get e.left
    encode big (locals.get c) c (tags.get c).1 (cut.get c) (rad.get c) e.weight

def value (w : ℝ≥0) : Code (Block es conn s j)→ℝ≥0
  | .zero => 0
  | .exact => w
  | .localBand c k => ((private_).get c).value k
  | .globalBand k => (shared).value k

theorem read (k : Ord es conn s j) :
    let e := (G).get k
    let c := owner es conn s j e.left
    (run es conn s j).get k=encode shared ((private_).get c) c ((modes).get c)
      ((fees).get c) ((minR).get c) e.weight := by
  rw [run,show (Vector.map _ _).get k=_ from Vector.getElem_map _ k.isLt]
  simp only
  rw [(NativeSubatomBlockWork.read es conn s j _).1]
  rfl

theorem bound (k : Ord es conn s j) :
    let e := (G).get k
    e.weight≤(maxE).get (owner es conn s j e.left) := by
  let i := (NativeSubatomTinyParts.original es conn s j).get k
  have at_ : (G).get k=(edges es conn s j).get i := Vector.getElem_map _ k.isLt
  rw [at_]
  let c := owner es conn s j ((edges es conn s j).get i).left
  have p := (NativeSubatomBlockWindows.grouped es conn s j c i).mpr ⟨List.get_mem _ k,rfl⟩
  have h := (NativeSubatomBlockWindows.below (fun t => ((edges es conn s j).get t).weight)
    ((NativeSubatomBlockWindows.bundles es conn s j).get c) ((maxE).get c)).mp
    (show _≤_ from (show (maxE).get c=_ from Vector.getElem_map _ c.isLt).ge)
  exact h i p

def Approx (w h : ℝ≥0) : Prop := (w=0 ∧ h=0) ∨ (h≤w ∧ w<2*h)

theorem enclosure (k : Ord es conn s j) :
    let w := ((G).get k).weight
    Approx w (value es conn s j w ((run es conn s j).get k).1) := by
  let e := (G).get k
  let w := e.weight
  let c := owner es conn s j e.left
  let z := (minR).get c
  let t := (fees).get c
  let h := (maxE).get c
  have high : w≤h := bound es conn s j k
  have rd := read es conn s j k
  change (run es conn s j).get k=encode shared ((private_).get c) c ((modes).get c) t z w at rd
  change Approx w (value es conn s j w ((run es conn s j).get k).1)
  rw [rd]
  by_cases cheap : w<t
  · simp only [encode,ite_eq_left cheap,value]
    by_cases zero : w=0
    · exact .inl ⟨zero,zero⟩
    · exact .inr ⟨le_rfl,by simpa only [two_mul,lt_add_iff_pos_right] using (pos_iff_ne_zero.mpr zero : 0<w)⟩
  · simp only [encode,ite_eq_right cheap]
    cases tag : (modes).get c with
    | zero => exact .inl ⟨nonpos_iff_eq_zero.mp (high.trans_eq (NativeSubatomBlockWindows.zero es conn s j c tag).2),rfl⟩
    | isolated =>
      have eq : t=z := NativeSubatomMeshCut.independent es conn s j c (.inr tag)
      have zw : z≤w := eq ▸ le_of_not_gt cheap
      obtain ⟨_,r,_,got,pred,half,_,_⟩ := NativeSubatomLocalGrid.locate es conn s j c tag w zw (high.trans (le_max_right ..))
      rw [got]
      exact .inr ⟨pred.2.1,half⟩
    | aligned i =>
      obtain ⟨_,r,_,got,pred,half,_,_⟩ := NativeSubatomBandGrid.locate es conn s j _ (NativeSubatomMeshCut.registered es conn s j c i tag)
        (max z w) (le_max_left ..) (max_le_max_left _ high)
      change locate shared i (max z w)=some r at got
      change Approx w (value es conn s j w (((locate shared i (max z w)).elim (.zero,2) (fun r => (.globalBand r.index,2+r.comparisons))).1))
      rw [got]
      by_cases small : w≤z
      · rw [max_eq_left small] at got pred half
        obtain ⟨r0,rd0,cut0,_,_⟩ := NativeSubatomMeshCut.aligned es conn s j c i tag
        have same : r=r0 := Option.some.inj (got.symm.trans rd0)
        subst r0
        have lim : t≤w := le_of_not_gt cheap
        change (fees).get c≤w at lim
        rw [cut0] at lim
        exact .inr ⟨lim,small.trans_lt half⟩
      · rw [max_eq_right (le_of_not_ge small)] at pred half
        exact .inr ⟨pred.2.1,half⟩

end UndirectedSSSP.NativeSubatomRoundedInner

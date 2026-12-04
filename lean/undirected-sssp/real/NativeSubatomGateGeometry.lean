import NativeSubatomGateThreshold
import ExecutionBridge

/-! The computed whole-path gate pays the actual physical arm of its site.
A macro starts at two distinct owners. Each following numbered row can
raise a radius only to the maximum of the old radius and its own price. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomGateGeometry
open scoped NNReal
open OriginalSSSP (Edges)
open LocalArms (Uses)
open LocalCopies (Arc)
open NativeLocalGatePass (Price)
open NativeWideBlocks (decode index price reset)
open NativeGateBlockFlow (tail head)
open TruncatedPrim (Connected)
open NativeSubatomProgram (q rows)
open NativeSubatomGateThreshold (Step Reached values theta)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "f" => NativeLocalArmBounds.forest es conn s
local notation "mac" => (q es conn s j).macros.get
local notation "net" => NativeSubatomGateRows.edges es conn s j

abbrev radius := LocalAdmission.radii es (NativeLocalArmBounds.forest es conn s)

theorem physical (a : Arc n m) (mem : a∈rows es conn s j) :
    (a.id=none ∧ a.tail.site=a.head.site) ∨ ∃i,a.id=some i ∧ Uses es a.tail.site i a.head.site := by
  obtain ⟨real,_⟩ := List.mem_filter.mp mem
  unfold NativeDistortedBank.rows at real
  rw [NativeLocalStateBank.bank_exact] at real
  change a∈NativeWideBlocks.bank es (NativeSubatomProgram.grid es conn s j) mac at real
  have proof := ExecutionBridge.actual_arc (es:=es) real
  cases code : a.id with
  | none =>
    exact .inl ⟨rfl,(ExecutionBridge.turn_incidence (by simpa only [ExecutionBridge.augmentedId,code,ExecutionBridge.arcWeight] using proof)).2⟩
  | some i =>
    exact .inr ⟨i,rfl,ExecutionBridge.numbered_incidence_iff.mp (by
      simpa only [ExecutionBridge.augmentedId,ExecutionBridge.arcWeight,code] using proof)⟩

theorem separates {x y : Fin n} {i : Fin m} (inc : Uses es x i y) (macro_ : mac i=true) :
    NativeLocalArmBounds.owner es conn s x≠NativeLocalArmBounds.owner es conn s y := by
  intro same
  have clear_ := (LocalAdmission.macro_exact f inc).mpr (by rw [show (LocalArms.data es f x).owner=(LocalArms.data es f y).owner from same];exact .nil _)
  have mask := congrFun (NativeLocalFastStage.mask es conn s) i
  change (NativeLocalFastStage.physical es conn s).macros.get i=true at macro_
  rw [mask,clear_] at macro_
  contradiction

theorem macro_radius (a : Arc n m) (mem : a∈rows es conn s j) (macro_ : reset mac a=true) :
    max (radius es conn s a.tail.site) (radius es conn s a.head.site)≤price es a := by
  rcases physical es conn s j a mem with ⟨z,_⟩|⟨i,id,inc⟩
  · simp [reset,z] at macro_
  · have kind : mac i=true := by simpa [reset,id] using macro_
    have covers : OwnerForest.Covers es (NativeLocalEntrance.keep es conn).get := by
      rw [NativeLocalEntrance.keep_exact];exact OriginalLocal.covered es
    have paid := OwnerForest.different_pays covers (NativeLocalPivots.bits es conn s).get inc (separates es conn s j inc kind)
    rw [price,id,Option.elim_some]
    exact_mod_cast paid

theorem adjacent (a : Arc n m) (mem : a∈rows es conn s j) (rev : Bool) :
    let x := (if rev then a.head else a.tail).site
    let y := (if rev then a.tail else a.head).site
    radius es conn s y≤max (price es a) (radius es conn s x) := by
  have covers : OwnerForest.Covers es (NativeLocalEntrance.keep es conn).get := by
    rw [NativeLocalEntrance.keep_exact];exact OriginalLocal.covered es
  have mini := OwnerForest.minimal covers (NativeLocalPivots.bits es conn s).get
  rcases physical es conn s j a mem with ⟨z,same⟩|⟨i,id,inc⟩
  · cases rev <;> simpa only [Bool.false_eq_true,↓reduceIte,same] using le_max_right (price es a) (radius es conn s a.head.site)
  · cases rev
    · simpa only [Bool.false_eq_true,↓reduceIte,price,id,Option.elim_some] using
        (show radius es conn s a.head.site≤max (es.get i).weight (radius es conn s a.tail.site) by exact_mod_cast LocalAdmission.edge_level mini inc.reverse)
    · simpa only [↓reduceIte,price,id,Option.elim_some] using
        (show radius es conn s a.tail.site≤max (es.get i).weight (radius es conn s a.head.site) by exact_mod_cast LocalAdmission.edge_level mini inc)

private theorem propagate (rev : Bool) (limit : ℝ≥0) {x y}
    (path : Bottleneck.Path (Step es conn s j rev (·≤(limit:Price))) x y)
    (old : radius es conn s (decode x).site≤limit) : radius es conn s (decode y).site≤limit := by
  induction path with
  | nil => exact old
  | cons edge _ ih =>
    obtain ⟨i,rfl,rfl,cheap⟩ := edge
    let a := (NativeSubatomGateRows.originals es conn s j).get i
    have ordinary : a∈NativeSubatomGateRows.ordinary es conn s j := List.get_mem _ i
    have mem : a∈rows es conn s j := (List.mem_filter.mp ordinary).1
    have paid : price es a≤limit := by
      change (((net).get i).weight:Price)≤(limit:Price) at cheap
      rw [NativeSubatomGateRows.get] at cheap
      exact WithTop.coe_le_coe.mp cheap
    apply ih
    have near := adjacent es conn s j a mem rev
    cases rev <;> simp only [head,tail,NativeSubatomGateRows.get,Bool.false_eq_true,↓reduceIte,NativeWideBlocks.decode_index] at old ⊢ <;> exact near.trans (max_le paid old)

theorem reached (rev : Bool) (limit : ℝ≥0) (x : Fin (4*n))
    (found : Reached es conn s j rev (·≤(limit:Price)) x) : radius es conn s (decode x).site≤limit := by
  obtain ⟨a,mem,macro_,cheap,path⟩ := found
  apply propagate es conn s j rev limit path
  have paid := (macro_radius es conn s j a mem macro_).trans (WithTop.coe_le_coe.mp cheap)
  rw [NativeWideBlocks.decode_index]
  cases rev
  · exact (le_max_right ..).trans paid
  · exact (le_max_left ..).trans paid

theorem pays (x : Fin (4*n)) : (radius es conn s (decode x).site:Price)≤(theta es conn s j).get x := by
  cases val_ : (theta es conn s j).get x with
  | none => exact le_top
  | some p =>
    have ok : (theta es conn s j).get x≤(p:Price) := val_.le
    have found := ((NativeSubatomGateThreshold.exact es conn s j (·≤(p:Price)) (fun a b => a.trans b) (by simp) x).mp ok).1
    exact WithTop.coe_le_coe.mpr (reached es conn s j false p x found)

end UndirectedSSSP.NativeSubatomGateGeometry

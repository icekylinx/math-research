import NativeSubatomClockCut
import NativeSubatomThresholdCycles
import NativeSubatomSparseBranches

/-! A strict cut in the physical metric on true zero classes is
exactly the strict rounded cut on its original occurrences. This
lets normalized child transitions use the genuine local planning
cycle theorem. -/
noncomputable section
namespace UndirectedSSSP.NativeSubatomClockOrigins
open scoped NNReal
open OriginalSSSP (Edges)
open TruncatedPrim (Connected)
open NativeMergeHierarchy (Tree)
open NativeSubatomPhysicalForest (Branch Row Slot)
open NativeSubatomMergeEdges (Point real)
open NativeSubatomSparseDivergence (combined)
open NativeSubatomSparseBranches (Facts)
open NativeSubatomOrdinalBands (record stamp)
open NativeSubatomClockCut (Low)
open NativeSubatomIsolatedReplay (priced)
variable {n m : Nat} (es : Edges n m) (conn : Connected (OriginalLocal.tagged es)) (s : Fin n) (j : Nat)
set_option quotPrecheck false
local notation "F" => NativeSubatomPhysicalForest.forest es conn s j
local notation "K" => NativeSubatomZeroNames.cell es conn s j
local notation "H" => NativeSubatomPricedForest.fee es conn s j
local notation "P" => NativeSubatomSparseInput.price es conn s j
local notation "L" => NativeSubatomPositiveProjection.length es conn s j
local notation "T" => Branch es conn s j
local notation "S" => Slot es conn s j
local notation "mv" => NativeSubatomPositiveProjection.metric K H L

theorem cuts (prior : Option S) (t : T) (f : Facts es conn s j prior t) (v : ℝ≥0) (positive : 0<v)
    (x y : Point n) (lx : x∈t.leaves) (ly : y∈t.leaves) :
    (mv t).Cut (Low v) (K x) (K y) ↔ (priced H t).Cut (·<v) x y := by
  induction t generalizing prior with
  | leaf a =>
    have ax := List.mem_singleton.mp lx
    have ay := List.mem_singleton.mp ly
    exact ⟨fun _ => ⟨ax,ay⟩,fun _ => ⟨congrArg K ax,congrArg K ay⟩⟩
  | join l e r il ir =>
    have covered := NativeSubatomPositiveLeaves.projection K H L (.join l e r) f.joined f.ordered
      (fun _ mem => NativeSubatomSparseBranches.free es conn s j (f.input mem))
    by_cases pos : 0<H e
    · obtain ⟨lf,rf⟩ := NativeSubatomSparseBranches.inheritFacts es conn s j prior l r e f pos
      have left := NativeSubatomSparseBranches.original es conn s j _ l r e f pos x lx
      have right := NativeSubatomSparseBranches.original es conn s j _ l r e f pos y ly
      simp only [combined,NativeSubatomOrdinalBands.leaves] at left right
      rw [NativeSubatomPositiveProjection.metric,dite_eq_left pos]
      constructor
      · rintro (a|b|⟨top,_,_⟩)
        · have ends := Tree.cut_inside _ _ a
          exact .inl ((il _ lf (left.1.mp ends.1) (right.1.mp ends.2)).mp a)
        · have ends := Tree.cut_inside _ _ b
          exact .inr (.inl ((ir _ rf (left.2.mp ends.1) (right.2.mp ends.2)).mp b))
        · have small : H e<v := by exact_mod_cast top
          have cx := NativeSubatomThresholdCycles.leaves es conn s j (Tree.join l e r)
          have both : x∈(priced H (Tree.join l e r)).leaves ∧ y∈(priced H (Tree.join l e r)).leaves := by rw [cx];exact ⟨lx,ly⟩
          exact .inr (.inr ⟨small,both⟩)
      · rintro (a|b|⟨small,_,_⟩)
        · have ends := Tree.cut_inside _ _ a
          rw [NativeSubatomThresholdCycles.leaves] at ends
          exact .inl ((il _ lf ends.1 ends.2).mpr a)
        · have ends := Tree.cut_inside _ _ b
          rw [NativeSubatomThresholdCycles.leaves] at ends
          exact .inr (.inl ((ir _ rf ends.1 ends.2).mpr b))
        · have low : ((H e:ℝ)<(v:ℝ)) := by exact_mod_cast small
          have together := And.intro (covered.1 x lx) (covered.1 y ly)
          rw [NativeSubatomPositiveProjection.metric,dite_eq_left pos] at together
          exact .inr (.inr ⟨low,together⟩)
    · have zero := nonpos_iff_eq_zero.mp (not_lt.mp pos)
      have ax := covered.1 x lx
      have ay := covered.1 y ly
      rw [NativeSubatomPositiveProjection.metric,dite_eq_right pos] at ax ay ⊢
      have cx := NativeSubatomThresholdCycles.leaves es conn s j (Tree.join l e r)
      have both : x∈(priced H (Tree.join l e r)).leaves ∧ y∈(priced H (Tree.join l e r)).leaves := by rw [cx];exact ⟨lx,ly⟩
      exact ⟨fun _ => .inr (.inr ⟨zero ▸ positive,both⟩),fun _ => ⟨List.mem_singleton.mp ax,List.mem_singleton.mp ay⟩⟩

end UndirectedSSSP.NativeSubatomClockOrigins

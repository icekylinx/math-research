import NativeAdjacentRetime
import NativeAdjacentBoundaries

/-! The horizontal mass in each retimed cluster equals the full
inorder traversal length, including the operand of every real join.
The stored physical radius fits this mass for the actual metric on
the cluster. -/
noncomputable section
namespace UndirectedSSSP.NativeAdjacentRetimeMass
open scoped NNReal
open NativeCappedForest (ClockTree)
open NativeReserveMetricBounds (names span)
open NativeAdjacentBoundaries (edges boundary)
open NativeAdjacentRetime (metric gap)
open NativePhysicalRetime (metricMass)
open NativeClockGaps (Leg Anchors)
open MarkTree (Site)
variable {A V I : Type*} {G : OriginalOutput.Graph V ℝ≥0 I} {pts : Anchors A V}

theorem bridge (quote : A→A→ℝ≥0) (xs ys : List A) :
    ((boundary xs ys).map (fun ab => quote ab.1 ab.2)).sum=gap quote xs.getLast? ys.head? := by
  cases a : xs.getLast? <;> cases b : ys.head? <;> simp [boundary,gap,a,b]

theorem costs (quote : A→A→ℝ≥0) (t : ClockTree) (pos : CompleteNativeGrid.PositiveWidths t) (name : Site t→Option A) :
    metricMass (metric quote t pos name)=(((edges t name).map (fun e => quote e.2.1 e.2.2)).sum:ℝ≥0) := by
  induction t with
  | vertex b => simp [metric,NativeAdjacentRetime.run,metricMass,edges]
  | join l w r il ir =>
    have left := il pos.2.1 (name ∘ Site.left)
    have right := ir pos.2.2 (name ∘ Site.right)
    change (gap quote (NativeAdjacentRetime.run quote l _ _).last (NativeAdjacentRetime.run quote r _ _).first:ℝ)+
      metricMass (metric quote l _ _)+metricMass (metric quote r _ _)=_
    rw [left,right,(NativeAdjacentRetime.ends quote l pos.2.1 (name ∘ Site.left)).2,
      (NativeAdjacentRetime.ends quote r pos.2.2 (name ∘ Site.right)).1]
    simp only [edges,List.map_append,List.sum_append,List.map_map,Function.comp_def,bridge,NNReal.coe_add]
    ring

theorem exact (quote : A→A→ℝ≥0) (t : ClockTree) (pos : CompleteNativeGrid.PositiveWidths t) (name : Site t→Option A) :
    metricMass (metric quote t pos name)=(span quote (names t name):ℝ) := by
  rw [costs,NativeAdjacentBoundaries.total]

theorem congruent {xs : List A} (p q : A→A→ℝ≥0) (same : ∀a∈xs,∀b∈xs,p a b=q a b) :
    span p xs=span q xs := by
  rw [NativeReserveMetricBounds.zipped,NativeReserveMetricBounds.zipped]
  congr 1
  apply List.map_congr_left
  intro x mem
  exact same _ (List.of_mem_zip mem).1 _ (List.mem_of_mem_tail (List.of_mem_zip mem).2)

theorem radius (quote dist : A→A→ℝ≥0) (triangle : ∀a b c,dist a c≤dist a b+dist b c)
    (roads : ∀a b,Leg G pts a b) (priced : ∀a b,(roads a b).cost=(quote a b:ℝ)) (t : ClockTree)
    (pos : CompleteNativeGrid.PositiveWidths t) (name : Site t→Option A)
    (inside : ∀a∈names t name,∀b∈names t name,quote a b=dist a b) :
    ((NativePhysicalReserveTree.data roads t name).radius:ℝ)≤metricMass (metric quote t pos name) := by
  rw [exact,congruent quote dist inside]
  apply NNReal.coe_le_coe.mpr
  apply NativeReserveMetricBounds.radius dist triangle roads
  intro a ha b hb
  apply NNReal.coe_injective
  exact (priced a b).trans (congrArg NNReal.toReal (inside a ha b hb))

end UndirectedSSSP.NativeAdjacentRetimeMass

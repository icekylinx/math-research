import NativeAdjacentPhysicalPlan
/-! The permanent-cap bill of the actual adjacent retiming is
bounded by its physical DFS boundary ledger, retaining each boundary's
own original clock unit. -/
noncomputable section
namespace UndirectedSSSP.NativeAdjacentAllowance
open scoped NNReal
open NativeCappedForest (ClockTree)
open NativePhysicalRetime (T)
open NativeAdjacentRetime (gap metric)
open NativeAdjacentBoundaries (edges boundary)
open NativeReserveMetricBounds (names)
open NativeScaleRoots (Metric)
open NativeMergeHierarchy (Tree)
open MarkTree (Site)
variable {A : Type}

def bill (quote : A→A→ℝ≥0) (t : ClockTree) (name : Site t→Option A) :=
  ((edges t name).map (fun e => (quote e.2.1 e.2.2:ℝ)/e.1)).sum

theorem weighted (quote : A→A→ℝ≥0) (t : ClockTree) (pos : CompleteNativeGrid.PositiveWidths t) (name : Site t→Option A) :
    ((metric quote t pos name).links.map (fun e => (e.height.length:ℝ)/e.height.height)).sum=bill quote t name := by
  induction t with
  | vertex b => simp [metric,NativeAdjacentRetime.run,Tree.links,bill,edges]
  | join l w r il ir =>
    let ln := names l (name ∘ Site.left)
    let rn := names r (name ∘ Site.right)
    have mid : ((boundary ln rn).map (fun ab => (quote ab.1 ab.2:ℝ)/w)).sum=(gap quote ln.getLast? rn.head?:ℝ)/w := by
      cases a : ln.getLast? <;> cases b : rn.head? <;> simp [boundary,gap,a,b]
    have left := il pos.2.1 (name ∘ Site.left)
    have right := ir pos.2.2 (name ∘ Site.right)
    unfold bill at left right ⊢
    simp only [Function.comp_def] at left right
    change (((metric quote l _ _).join _ (metric quote r _ _)).links.map _).sum=_
    simp only [edges,Tree.links,List.map_append,List.map_cons,List.sum_append,List.sum_cons,List.map_map,Function.comp_def]
    rw [left,right]
    change (gap quote (NativeAdjacentRetime.run quote l _ _).last (NativeAdjacentRetime.run quote r _ _).first:ℝ)/w+_=_
    rw [(NativeAdjacentRetime.ends quote l pos.2.1 (fun x => name x.left)).2,(NativeAdjacentRetime.ends quote r pos.2.2 (fun x => name x.right)).1]
    dsimp [ln,rn,Function.comp_def] at mid
    rw [mid]
    ring

theorem count (quote : A→A→ℝ≥0) (t : ClockTree) (pos : CompleteNativeGrid.PositiveWidths t) (name : Site t→Option A) :
    (metric quote t pos name).links.length+1=OrderedCuts.rank.lpack t := by
  induction t with
  | vertex => rfl
  | join l w r il ir =>
    have left := il pos.2.1 (name ∘ Site.left)
    have right := ir pos.2.2 (name ∘ Site.right)
    change (((metric quote l _ _).join _ (metric quote r _ _)).links).length+1=_
    simp only [Tree.links,List.length_cons,List.length_append,OrderedCuts.rank.lpack]
    omega

theorem actual (quote : A→A→ℝ≥0) (t : ClockTree) (pos : CompleteNativeGrid.PositiveWidths t)
    (order : OrderedCuts.Hierarchy t) (name : Site t→Option A) :
    NativeScaleClocks.allowance none (NativeScaleMass.native 2 (by decide) (metric quote t pos name))≤
      11*(OrderedCuts.rank.lpack t:ℝ)+8*bill quote t name := by
  let raw := metric quote t pos name
  have posted := NativeScaleClocks.measured_allowance 2 (by decide) raw (NativeAdjacentPhysicalPlan.ordered quote t pos order name)
  have cardinal : (raw.links.length:ℝ)≤OrderedCuts.rank.lpack t := by
    exact_mod_cast (Nat.le_succ raw.links.length).trans_eq (count quote t pos name)
  rw [show (raw.links.map (fun e => (e.height.length:ℝ)/e.height.height)).sum=bill quote t name from weighted quote t pos name] at posted
  norm_num at posted
  linarith only [posted,cardinal]

end UndirectedSSSP.NativeAdjacentAllowance

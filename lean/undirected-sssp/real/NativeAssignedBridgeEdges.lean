import NativeMixedFrameBoundaries

/-! Extract precisely the three joining boundaries between physical child
groups at each frame fork. Each returned edge is an actual registered
adjacency at its own unit, with packet-internal adjacencies excluded. -/
noncomputable section
namespace UndirectedSSSP.NativeAssignedBridgeEdges
open scoped NNReal
open NativeCappedForest (ClockTree)
open NativeRegularExtremes (Frame)
open NativeAdjacentBoundaries (boundary edges)
open NativeReserveMetricBounds (names)
open NativeMixedFrameBoundaries (bridges seam)
open MarkTree (Site)
variable {A : Type}

def link {l r : ClockTree} (w : ℝ) (name : Site (.join l w r)→Option A) :=
  (boundary (names l (name ∘ Site.left)) (names r (name ∘ Site.right))).map (fun p => (w,p))

def list : {t : ClockTree} → (f : Frame t) → (Site f.tree→Option A) → List (ℝ×A×A)
  | _,.leaf _,_ => []
  | _,.fork w _ _ L R,name =>
    link w name ++ list L (name ∘ Site.right ∘ Site.left ∘ Site.left) ++ link w (name ∘ Site.right ∘ Site.left) ++
      list R (name ∘ Site.right ∘ Site.left ∘ Site.right) ++ link w (name ∘ Site.right)

theorem charged (price : A→A→ℝ≥0) {t : ClockTree} (f : Frame t) (name : Site f.tree→Option A) :
    ((list f name).map (fun e => (price e.2.1 e.2.2:ℝ)/e.1)).sum=bridges price f name := by
  induction f with
  | leaf => rfl
  | @fork l r w front rear L R il ir =>
    simp only [list,bridges,List.map_append,List.sum_append,link,seam,List.map_map,Function.comp_def,il,ir]
    abel

private theorem lifted {l r : ClockTree} (w : ℝ) (name : Site (.join l w r)→Option A) {xs ys : List (ℝ×A×A)}
    (low : xs.Sublist (edges l (name ∘ Site.left))) (high : ys.Sublist (edges r (name ∘ Site.right))) :
    (xs++link w name++ys).Sublist (edges (.join l w r) name) :=
  (low.append (List.Sublist.refl _)).append high

theorem occurs {t : ClockTree} (f : Frame t) (name : Site f.tree→Option A) : (list f name).Sublist (edges f.tree name) := by
  induction f with
  | leaf => exact .slnil
  | @fork l r w front rear L R il ir =>
    let center := name ∘ Site.right ∘ Site.left
    let right := name ∘ Site.right
    have core := lifted w center (il (center ∘ Site.left)) (ir (center ∘ Site.right))
    have back := lifted w right core (List.nil_sublist _)
    have whole := lifted w name (List.nil_sublist _) back
    simp only [list,center,right,List.nil_append,List.append_nil,List.append_assoc] at whole ⊢
    exact whole

end UndirectedSSSP.NativeAssignedBridgeEdges

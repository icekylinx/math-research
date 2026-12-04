import NativePhysicalRetime
import NativeReserveMetricBounds

/-! Physical scale lengths use exactly the last real address on the
left and the first real address on the right. Each old boundary is
therefore retained once even along an equal-unit binary chain. -/
noncomputable section
namespace UndirectedSSSP.NativeAdjacentRetime
open scoped NNReal
open NativePhysicalRetime (T original flag leaf)
open NativeScaleRoots (Metric)
open NativeCappedForest (ClockTree)
open NativeReserveMetricBounds (names)
open MarkTree (Site)
variable {A : Type*}

structure Data (A : Type*) where
  first : Option A
  last : Option A
  metric : T

def gap (quote : A→A→ℝ≥0) : Option A→Option A→ℝ≥0
  | some a,some b => quote a b
  | _,_ => 0

def run (quote : A→A→ℝ≥0) : (t : ClockTree)→CompleteNativeGrid.PositiveWidths t→(Site t→Option A)→Data A
  | .vertex b,_,name => ⟨name (.vertex b),name (.vertex b),.leaf (leaf b)⟩
  | .join l w r,pos,name =>
    let left := run quote l pos.2.1 (name ∘ Site.left)
    let right := run quote r pos.2.2 (name ∘ Site.right)
    let m : Metric := ⟨w,pos.1,gap quote left.last right.first⟩
    ⟨left.first.orElse (fun _ => right.first),right.last.orElse (fun _ => left.last),.join left.metric ⟨0,0,(),m⟩ right.metric⟩

def metric (quote : A→A→ℝ≥0) (t : ClockTree) (pos : CompleteNativeGrid.PositiveWidths t) (name : Site t→Option A) :=
  (run quote t pos name).metric

def lengths (quote : A→A→ℝ≥0) (t : ClockTree) (pos : CompleteNativeGrid.PositiveWidths t) (name : Site t→Option A) :=
  (metric quote t pos name).links.map (fun e => (e.height.height,e.height.length))

theorem shape (quote : A→A→ℝ≥0) (t : ClockTree) (pos : CompleteNativeGrid.PositiveWidths t) (name : Site t→Option A) :
    original (run quote t pos name).metric=t := by
  induction t with
  | vertex b => simp [run,original,NativePhysicalRetime.mark]
  | join l w r il ir => simp only [run,original,il,ir]

theorem ends (quote : A→A→ℝ≥0) (t : ClockTree) (pos : CompleteNativeGrid.PositiveWidths t) (name : Site t→Option A) :
    (run quote t pos name).first=(names t name).head? ∧ (run quote t pos name).last=(names t name).getLast? := by
  induction t with
  | vertex b =>
    cases found : name (.vertex b) <;> simp [run,names,NativeColdLeaves.listed,found]
  | join l w r il ir =>
    obtain ⟨a,b⟩ := il pos.2.1 (name ∘ Site.left)
    obtain ⟨c,d⟩ := ir pos.2.2 (name ∘ Site.right)
    have list : names (l.join w r) name=names l (name ∘ Site.left)++names r (name ∘ Site.right) := by
      simp only [names,NativeColdLeaves.listed,List.filterMap_append]
    simp only [run,a,b,c,d,list,List.head?_append,List.getLast?_append]
    exact ⟨by cases (names l (name ∘ Site.left)).head? <;> rfl,by cases (names r (name ∘ Site.right)).getLast? <;> rfl⟩

theorem joined (quote : A→A→ℝ≥0) (l r : ClockTree) (w : ℝ) (pos : CompleteNativeGrid.PositiveWidths (l.join w r))
    (name : Site (l.join w r)→Option A) :
    lengths quote (l.join w r) pos name=
      (w,gap quote (names l (name ∘ Site.left)).getLast? (names r (name ∘ Site.right)).head?) ::
        (lengths quote l pos.2.1 (name ∘ Site.left)++lengths quote r pos.2.2 (name ∘ Site.right)) := by
  simp only [lengths,metric,run,NativeMergeHierarchy.Tree.links,List.map_cons,List.map_append,ends]

end UndirectedSSSP.NativeAdjacentRetime

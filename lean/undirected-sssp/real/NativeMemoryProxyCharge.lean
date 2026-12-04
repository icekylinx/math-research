import NativeMemorySharedScope
import NativeMemoryShort

/-! Transport a paid move from the selected original J to any callback
sharing its active container. Equal-width contraction in the fully
moved root makes the two physical comparisons transitive at their maximum. -/
noncomputable section
namespace UndirectedSSSP.NativeMemoryProxyCharge
open scoped NNReal
open NativeCappedForest (ClockTree)
open NativeOldRegistration (test localTest)
open OrderedCuts (Hierarchy Location)
open NativeMemoryRegistration (micro)
open NativeMemoryCopies (old)
open NativeBodyMemory (radius)
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle roster scope)
open MarkTree (Site)

theorem chain {trees : Nat→ClockTree} (x c y : Location trees) (shape : Hierarchy (trees x.tree))
    (home : x.tree=c.tree) (fee : ℝ) (first : test fee x c=true) (second : test fee c y=true) : test fee x y=true := by
  obtain ⟨i,x⟩ := x;obtain ⟨k,c⟩ := c;obtain ⟨j,y⟩ := y
  change i=k at home;subst k
  by_cases equal : i=j
  · subst j
    simp only [test,dite_eq_left rfl] at first second ⊢
    apply (NativeOldRegistration.localTest_exact ..).mpr
    apply (OrderedCuts.permits_iff shape _ _).mpr
    exact ((OrderedCuts.permits_iff shape _ _).mp ((NativeOldRegistration.localTest_exact ..).mp first)).trans
      ((OrderedCuts.permits_iff shape _ _).mp ((NativeOldRegistration.localTest_exact ..).mp second))
  · simpa only [test,dite_eq_right equal] using second

variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size) (δ ε : ℝ)
local notation "G" => geometry q p
local notation "point" => NativeMemoryJobs.clock q p D δ ε (micro q)

theorem actual (ep : 0≤ε) (c x y : Handle q D) (named : x∈roster q p D)
    (same : (point c).tree=(point x).tree) (shared : scope q p D δ ε c=scope q p D δ ε x)
    (fee : ℝ) (nn : 0≤fee) (paid : test fee (point x) (point y)=true) :
    test (max (max (micro q) (2*ε*radius G x.site)) fee) (point c) (point y)=true := by
  let start := max (micro q) (2*ε*radius G x.site)
  let charge := max start fee
  have within := (NativeMemorySharedScope.actual q p D δ ε ep x c x named rfl rfl same shared).2
  have left := NativeMemoryShort.monotone (α:=start) ((NativeMemoryRegistration.micro_positive q).le.trans (le_max_left ..))
    (le_max_left start fee) (point c) (point x) within
  have right := NativeMemoryShort.monotone nn (le_max_right start fee) _ _ paid
  have ok := NativeMemoryJobs.root_valid q p D δ x ((NativeMemoryJobs.roster_exact q p D x).mp named).2
  let i : Fin D.count := ⟨_,ok⟩
  have entered := (NativeMemoryJobs.first q p D δ i.val).ordered (D.shapes i)
  have order := (NativeMemoryJobs.frames q p D δ ε (micro q) i.val).ordered (NativeLaneAnchors.ordered _ _ entered)
  apply chain (point c) (point x) (point y) _ same charge left right
  rw [same];exact order

end UndirectedSSSP.NativeMemoryProxyCharge

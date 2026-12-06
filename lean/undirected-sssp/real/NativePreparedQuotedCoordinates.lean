import NativePreparedQuotedLayout

/-! Convert an actual configured clock test into its registered root's
barrier inequality. Both coordinates come from the same physical family. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
namespace UndirectedSSSP.NativePreparedQuotedCoordinates
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters)
open NativeMemoryJobs (Forest Handle capacity)
open NativeOldRegistration (test localTest)
open OrderedCuts (Location)
open ProxyCalendar.ObservedForest (barrier)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
  (cfg : NativePreparedQuotedLayout.Configuration q p D)
local notation "H" => Handle q D
local notation "L" => NativePreparedQuotedLayout.raw q p D cfg
local notation "point" => cfg.family.clock
local notation "J" => NativeCopiedForest.Job q.addresses.size (2*capacity q D) D.count

theorem paid_at (j : J) (listed : j∈(L).jobs) (a b : H)
    (atA : (point a).tree=j.original.id) (atB : (point b).tree=j.original.id)
    (fee : ℝ) (nonneg : 0≤fee) (paid : test fee (point a) (point b)=true) :
    barrier (j.original.location.address a) (j.original.location.address b)≤fee := by
  obtain ⟨i,_,found⟩ := List.mem_filterMap.mp listed
  obtain ⟨sites,has,rfl⟩ := (NativeFiberJobs.shape ..).mp found
  change (point a).tree=i.val at atA
  change (point b).tree=i.val at atB
  change barrier (NativeFiberJobs.address cfg.family i a)
    (NativeFiberJobs.address cfg.family i b)≤fee
  unfold NativeFiberJobs.address
  change barrier (if h : (point a).tree=i.val then _ else _)
    (if h : (point b).tree=i.val then _ else _)≤fee
  rw [dite_eq_left atA,dite_eq_left atB]
  have convert {ts : Nat→MarkTree.Tree ℝ} (x y : Location ts) (i : Nat)
      (ax : x.tree=i) (bx : y.tree=i) (pays : test fee x y=true) :
      barrier ((congrArg ts ax) ▸ x.site) ((congrArg ts bx) ▸ y.site)≤fee := by
    rcases x with ⟨u,x⟩
    rcases y with ⟨v,y⟩
    change u=i at ax
    change v=i at bx
    subst u
    subst v
    have cuts : localTest fee x y=true := by simpa [test] using pays
    exact (NativeOldRegistration.localTest_barrier nonneg _ _).mp cuts
  exact convert _ _ _ atA atB paid

end UndirectedSSSP.NativePreparedQuotedCoordinates

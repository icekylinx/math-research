import NativePromotedContainers
import NativeMemoryTerminalBanks
import NativeMemoryActiveObserver

/-! Real passive-to-terminal and active-observer moves of the promoted physical
family. The terminal uses its actual shared rear bank, and the active packet
substitutes the issued observer at its new front-group tick. -/
noncomputable section
set_option quotPrecheck false
namespace UndirectedSSSP.NativePromotedTerminals
open scoped NNReal
open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle roster start)
open NativeMemoryRegistration (micro)
open NativeMemoryTargets (direction budget largest)
open NativeMemoryTerminalBanks (old_base bottom_le self)
open NativeMemoryCopies (bottom)
open NativePromotedMemoryJobs (targets clock scope)
open NativePromotedOperating (pointer)
open NativeOldRegistration (base test)
open NativeMemoryActiveObserver (substitute)
open NativeCappedForest (ClockTree)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
local notation "G" => geometry q p
local notation "T" => NativeRoles.table G
local notation "M" => NativeBodyMemory.fromGeometry G

private theorem targetRear (δ ε : ℝ) (a : Handle q D) (mem : a∈roster q p D) (j : Fin (geometry q p).bodyCount)
    (owner : ((T).get a.site).body=some j) (mode : direction a.role.role=some false) :
    NativeMemoryRear.Rear (targets q p D δ ε a).position := by
  obtain ⟨v,x,_,found⟩ := NativePromotedMemoryJobs.lookup q p D δ ε a mem j owner mode
  exact ⟨_,_,_,found⟩

theorem rear (δ ε : ℝ) (x y : Handle q D) (xm : x∈roster q p D) (ym : y∈roster q p D)
    (i j : Fin (geometry q p).bodyCount) (ox : ((T).get x.site).body=some i) (oy : ((T).get y.site).body=some j)
    (modeX : direction x.role.role=some false) (modeY : direction y.role.role=some false)
    (root : (start q p D δ x).tree=(start q p D δ y).tree) (group : scope q p D δ ε x=scope q p D δ ε y)
    (virt : x.role.role.real=false) :
    test (if y.role.role.real then 0 else micro q) (clock q p D δ ε (micro q) x) (clock q p D δ ε (micro q) y)=true := by
  have h := NativeMemoryRear.pair (micro q) (NativeMemoryRegistration.micro_positive q) D.count (NativePromotedMemoryJobs.requests q p D δ ε (micro q))
    (start q p D δ x).tree (start q p D δ y).tree (targets q p D δ ε x).position (targets q p D δ ε y).position
    (NativeLaneAnchors.code x) (NativeLaneAnchors.code y) (targetRear q p D δ ε x xm i ox modeX)
    (targetRear q p D δ ε y ym j oy modeY) root group (by simp [NativePassiveForest.virtual_code,virt])
  rw [NativePassiveForest.virtual_code] at h
  unfold clock NativePromotedMemoryJobs.request NativePromotedMemoryPlan.requests NativeLaneForest.request
  cases bit : y.role.role.real <;> simpa only [bit,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] using h

theorem late (δ ε : ℝ) (ep : 0≤ε) (a b : Handle q D) (listed : a∈roster q p D) (actual : b∈roster q p D)
    (clone : a.role.role=.lateClone) (gate : b.role.role=.late) (site : a.site=b.site)
    (slot : NativeMemoryCopies.old a.slot=NativeMemoryCopies.old b.slot)
    (j : Fin (geometry q p).bodyCount) (owner : ((T).get a.site).body=some j) :
    test 0 (clock q p D δ ε (NativeMemoryRegistration.micro q) a) (clock q p D δ ε (NativeMemoryRegistration.micro q) b)=true := by
  have same : base a.role=base b.role := by
    simp only [base,clone,gate]
    exact congrArg (fun v => (⟨v,.late⟩ : NativeRoles.Address q.addresses.size)) site
  have loc := old_base q p D δ a b same slot
  have endOwner : ((T).get b.site).body=some j := site ▸ owner
  have first : direction a.role.role=some false := clone ▸ rfl
  have last : direction b.role.role=some false := gate ▸ rfl
  have le : budget M ε a≤budget M ε b := by
    simp only [budget,clone,gate,reduceCtorEq,ite_true,ite_false]
    exact mul_le_mul_of_nonneg_left ((bottom_le M a).trans_eq (congrArg (largest M) site)) ep
  have h := NativePromotedContainers.pass q p D δ ε ep j a b listed actual owner endOwner false first last le
    (by rw [loc]; exact self ..)
  rcases h with ⟨root,shared⟩|forward
  · have ahead := rear q p D δ ε a b listed actual j j owner endOwner first last root shared (clone ▸ rfl)
    simpa only [gate,NativeRoles.Role.real,ite_true] using ahead
  · exact forward

variable (δ ε : ℝ)
local notation "point" => NativePromotedMemoryJobs.clock q p D δ ε (micro q)
local notation "target" => NativePromotedMemoryJobs.targets q p D δ ε

theorem front (a : Handle q D) (listed : a∈roster q p D) (j : Fin (geometry q p).bodyCount)
    (owned : ((T).get a.site).body=some j) (active : direction a.role.role=some true) :
    (target a).position.tick=scope q p D δ ε a := by
  obtain ⟨v,y,_,found⟩ := NativePromotedMemoryJobs.lookup q p D δ ε a listed j owned active
  change (target a).position.tick=AffordablePlacement.front (target a).position.container
  rw [found]
  unfold NativePromotedBodyTargets.lookup
  have theoremAt {t : ClockTree} (c : AffordablePlacement.Container t) (u : MarkTree.Site t) (h : c.Holds u) :
      (NativePhysicalExtremes.extreme true c u h).tick=AffordablePlacement.front (NativePhysicalExtremes.extreme true c u h).container := by
    have pos := NativePhysicalExtremes.extreme_coords true c u h
    rw [pos.1,pos.2]
    rfl
  exact theoremAt _ _ _

theorem observer (a x y : Handle q D) (listed : a∈roster q p D) (named : x∈roster q p D)
    (head : y∈roster q p D) (j : Fin (geometry q p).bodyCount)
    (oa : ((T).get a.site).body=some j) (ox : ((T).get x.site).body=some j) (oy : ((T).get y.site).body=some j)
    (da : direction a.role.role=some true) (dx : direction x.role.role=some true) (dy : direction y.role.role=some true)
    (home : (point a).tree=(point x).tree) (same : scope q p D δ ε a=scope q p D δ ε x)
    (apart : scope q p D δ ε x≠scope q p D δ ε y)
    (zero : test 0 (point x) (point y)=true) : test 0 (point a) (point y)=true := by
  let i := (point x).tree
  have valid := NativeMemoryJobs.root_valid q p D δ x ((NativeMemoryJobs.roster_exact q p D x).mp named).2
  have widths := (NativeMemoryJobs.first q p D δ i).positive (D.positive ⟨i,valid⟩)
  have aa := front q p D δ ε a listed j oa da
  have xx := front q p D δ ε x named j ox dx
  have yy := front q p D δ ε y head j oy dy
  apply substitute (NativePromotedMemoryJobs.frames q p D δ ε (micro q)) (NativeMemoryRegistration.micro_positive q)
    (pointer q p D δ ε a) (pointer q p D δ ε x) (pointer q p D δ ε y) widths home (aa.trans (same.trans xx.symm))
    (fun eq => apart (xx.symm.trans (eq.trans yy))) _ zero
  intro equal
  have eq := NativePromotedMemoryJobs.unique q p D δ ε _ x y named head equal
  exact apart (congrArg (scope q p D δ ε) eq)

end UndirectedSSSP.NativePromotedTerminals

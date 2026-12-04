import NativePassiveContainers
import NativeMemoryShort

/-! A pair of occupied rear pointers in one old root/container reaches
the actual virtual bank. Starting from a virtual ticket its barrier is at
most the micro-unit to a virtual peer, and zero to an actual callback. -/
noncomputable section
set_option maxHeartbeats 1900000
set_option quotPrecheck false
namespace UndirectedSSSP.NativeMemoryRear
open scoped NNReal
open NativePhysicalExtremes (Position extreme site)
open NativeCappedForest (ClockTree)
open NativeLaneAnchors (tree point lift)
open NativeLaneForest (Request)
open NativePassiveForest (frames physical virtual)
open NativeScopedPlacements (anchor)
open NativeOldRegistration (test localTest)
open OrderedCuts (rank)
open AffordablePlacement (Container front)
open MarkTree (Site)

def Rear {t : ClockTree} (p : Position t) : Prop := ∃ (c : Container t) (x : Site t) (h : c.Holds x), p=extreme false c x h

theorem pair {ts : Nat → ClockTree} (ν : ℝ) (hp : 0<ν) (count : Nat) (pool : List (Request (fun i => tree ν (ts i))))
    (r s : Nat) (x : Position (ts r)) (y : Position (ts s)) (i j : Fin 16)
    (xRear : Rear x) (yRear : Rear y) (same : r=s) (group : front x.container=front y.container)
    (virt : virtual (16*rank (anchor x)+i.val)=true) :
    test (if virtual (16*rank (anchor y)+j.val) then ν else 0)
      (physical ν count pool ⟨r,lift ν x i⟩) (physical ν count pool ⟨s,lift ν y j⟩)=true := by
  subst s
  obtain ⟨c,a,ha,rfl⟩ := xRear
  obtain ⟨d,b,hb,rfl⟩ := yRear
  rw [(NativePhysicalExtremes.extreme_coords ..).1,(NativePhysicalExtremes.extreme_coords ..).1] at group
  obtain rfl := NativePassiveContainers.front_injective group
  rw [NativeScopedPlacements.moved_anchor] at virt ⊢
  have paid := NativePassiveContainers.rear ν hp ν (fun u => virtual (rank u)) (NativeLaneForest.localRows count pool r)
    c a b ha hb i j (by rwa [NativeLaneAnchors.rank_point])
  simp only [NativeLaneAnchors.rank_point] at paid
  change (if h : r=r then _ else _)=true
  rw [dite_eq_left rfl]
  exact (NativeOldRegistration.localTest_barrier (by split <;> linarith) _ _).mpr paid

open ExecutableFrontend (InputEdges SourceMask)
open NativeGroupedSolve (Parameters geometry)
open NativeMemoryJobs (Forest Handle roster start targets clock scope)
open NativeMemoryRegistration (micro)
open NativeMemoryTargets (direction)
variable {n m : Nat} {es : InputEdges n m ℝ≥0} {s : Fin n} {mask : SourceMask es s}
  (q : mask.Quotient) (p : Parameters) (D : Forest q.addresses.size)
local notation "T" => NativeRoles.table (geometry q p)

theorem target (δ ε : ℝ) (a : Handle q D) (mem : a∈roster q p D) (j : Fin (geometry q p).bodyCount)
    (owner : ((T).get a.site).body=some j) (mode : direction a.role.role=some false) :
    Rear (targets q p D δ ε a).position := by
  obtain ⟨v,x,_,found⟩ := NativeMemoryJobs.lookup q p D δ ε a mem j owner mode
  exact ⟨_,_,_,found⟩

theorem actual (δ ε : ℝ) (x y : Handle q D) (xm : x∈roster q p D) (ym : y∈roster q p D)
    (i j : Fin (geometry q p).bodyCount) (ox : ((T).get x.site).body=some i) (oy : ((T).get y.site).body=some j)
    (modeX : direction x.role.role=some false) (modeY : direction y.role.role=some false)
    (root : (start q p D δ x).tree=(start q p D δ y).tree) (group : scope q p D δ ε x=scope q p D δ ε y)
    (virt : x.role.role.real=false) :
    test (if y.role.role.real then 0 else micro q) (clock q p D δ ε (micro q) x) (clock q p D δ ε (micro q) y)=true := by
  have h := pair (micro q) (NativeMemoryRegistration.micro_positive q) D.count (NativeMemoryJobs.requests q p D δ ε (micro q))
    (start q p D δ x).tree (start q p D δ y).tree (targets q p D δ ε x).position (targets q p D δ ε y).position
    (NativeLaneAnchors.code x) (NativeLaneAnchors.code y) (target q p D δ ε x xm i ox modeX)
    (target q p D δ ε y ym j oy modeY) root group (by simp [NativePassiveForest.virtual_code,virt])
  rw [NativePassiveForest.virtual_code] at h
  unfold clock NativeMemoryJobs.request NativeLaneForest.request
  cases bit : y.role.role.real <;> simpa only [bit,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] using h

end UndirectedSSSP.NativeMemoryRear
